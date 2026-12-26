const dns = require('dns');
dns.setDefaultResultOrder('ipv4first');

const http = require('http');
const axios = require('axios');

// Native WebSocket (Node 22+) with automatic fallback to 'ws' package if installed
let WebSocketImpl = typeof globalThis.WebSocket === 'function' ? globalThis.WebSocket : null;
if (!WebSocketImpl) {
  try {
    WebSocketImpl = require('ws');
  } catch {
    WebSocketImpl = null;
  }
}

// ---------------------------------------------------------------------------
// Environment Variables (2 Telegram keys only)
// ---------------------------------------------------------------------------
const TELEGRAM_BOT_TOKEN = (process.env.TELEGRAM_BOT_TOKEN || '').trim();
const TELEGRAM_CHAT_ID = (process.env.TELEGRAM_CHAT_ID || '').trim();
const PORT = Number(process.env.PORT) || 10000;

if (!TELEGRAM_BOT_TOKEN || !TELEGRAM_CHAT_ID) {
  console.error('FATAL: TELEGRAM_BOT_TOKEN and TELEGRAM_CHAT_ID are required.');
  process.exit(1);
}

// ---------------------------------------------------------------------------
// Configuration & Constants
// ---------------------------------------------------------------------------
const SOL_SCAN_INTERVAL_MS = 95 * 1000; // 95 seconds (Solana: PumpPortal + RugCheck + Jupiter)
const BSC_SCAN_INTERVAL_MS = 120 * 1000; // 120 seconds (BSC: GeckoTerminal)
const MULTIPLIER_INTERVAL_MS = 90 * 1000; // 90 seconds (zero calls when empty)
const GECKO_429_COOLDOWN_MS = 120 * 1000; // 120 seconds pause on GeckoTerminal 429

const MAX_JUP_BATCH_SIZE = 50; // Jupiter Price v3 max mints per request
const MAX_GECKO_MULTI_BATCH = 30; // GeckoTerminal multi-pool max per request
const MAX_SOL_SAFETY_CHECKS_PER_CYCLE = 5; // Protect RugCheck rate limit
const MAX_BSC_SAFETY_CHECKS_PER_CYCLE = 5;

const MIN_AGE_MINUTES = 40;
const MAX_AGE_MINUTES = 60;
const MIN_LIQUIDITY_USD = 5000;
const MIN_VOLUME_H1_USD = 15000;
const MAX_BSC_TAX_RATIO = 0.05; // 5% max buy/sell tax

const CHAIN_COOLDOWN_MS = 15 * 60 * 1000; // 15 min cooldown per chain
const BSC_AFTER_SOL_DELAY_MS = 450 * 1000; // 7.5 min minimum after Solana alert
const MIGRATION_TTL_MS = 90 * 60 * 1000; // Keep PumpPortal migrations for 90 min
const MAX_TRACKED_AGE_MS = 24 * 60 * 60 * 1000; // Prune tracked tokens after 24h
const SAFETY_CACHE_TTL_MS = 20 * 60 * 1000;

const MILESTONES = [1.5, 2, 3, 5, 10, 15, 20, 25, 50, 100, 250, 500, 1000];

const GECKO_HEADERS = {
  'User-Agent': 'Mozilla/5.0',
  Accept: 'application/json;version=20230302',
};

const DEFAULT_HEADERS = {
  'User-Agent': 'Mozilla/5.0',
  Accept: 'application/json',
};

const IGNORED_SOL_MINTS = new Set([
  'So11111111111111111111111111111111111111112', // WSOL
  'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', // USDC
  'Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB', // USDT
]);

const IGNORED_BSC_ADDRESSES = new Set([
  '0xbb4cdb9cbd36b01bd1cbaebf2de08d9173bc095c', // WBNB
  '0x55d398326f99059ff775485246999027b3197955', // USDT
  '0x8ac76a51cc950d9822d68b83fe1ad97b32cd580d', // USDC
  '0xe9e7cea3dedca5984780bafc599bd69add087d56', // BUSD
]);

// ---------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------
const alertedContracts = new Set(); // Deduplication store across both chains
const trackedTokens = new Map(); // Map<key, TrackedToken>
const migrationCandidates = new Map(); // Map<mint, MigrationEvent>
const safetyCache = new Map(); // Map<key, { result, expiresAt }>

let geckoCooldownUntil = 0;
let solCooldownUntil = 0;
let bscCooldownUntil = 0;
let lastSolAlertAt = 0;
let lastBscAlertAt = 0;

let isScanningSol = false;
let isScanningBsc = false;
let isPublishing = false;
let isTracking = false;

let pumpWs = null;
let pumpReconnectTimer = null;
let pumpReconnectDelayMs = 5000;
let isShuttingDown = false;

// ---------------------------------------------------------------------------
// Keep-Alive HTTP Server (Render)
// ---------------------------------------------------------------------------
const server = http.createServer((req, res) => {
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('OK');
});

server.listen(PORT, () => {
  console.log(`[Server] Keep-alive HTTP server listening on port ${PORT}`);
});

// ---------------------------------------------------------------------------
// HTTP Clients
// ---------------------------------------------------------------------------
const geckoHttp = axios.create({
  timeout: 15000,
  headers: GECKO_HEADERS,
});

const publicHttp = axios.create({
  timeout: 15000,
  headers: DEFAULT_HEADERS,
});

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------
function normalizeKey(chain, address) {
  const clean = chain === 'bsc' ? address.toLowerCase() : address;
  return `${chain}:${clean}`;
}

function isIgnoredToken(chain, address) {
  if (chain === 'solana') return IGNORED_SOL_MINTS.has(address);
  if (chain === 'bsc') return IGNORED_BSC_ADDRESSES.has(address.toLowerCase());
  return true;
}

function escapeHtml(value) {
  return String(value ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;');
}

function formatUsd(num) {
  const n = Number(num);
  if (!Number.isFinite(n) || n <= 0) return 'N/A';
  if (n >= 1_000_000) return `$${(n / 1_000_000).toFixed(2)}M`;
  if (n >= 1_000) return `$${(n / 1_000).toFixed(1)}K`;
  return `$${n.toFixed(0)}`;
}

function formatPrice(num) {
  const n = Number(num);
  if (!Number.isFinite(n) || n <= 0) return '$0';
  if (n >= 1) return `$${n.toFixed(4)}`;
  if (n >= 0.0001) return `$${n.toFixed(6)}`;
  return `$${n.toFixed(8)}`;
}

function parseTimestampMs(raw) {
  if (!raw) return 0;
  if (typeof raw === 'number') {
    return raw > 1e12 ? raw : raw * 1000;
  }
  const parsed = Date.parse(String(raw));
  return Number.isFinite(parsed) ? parsed : 0;
}

function isValidSolanaMint(str) {
  return typeof str === 'string' && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(str);
}

function canPublishChain(chain, now) {
  if (chain === 'solana') {
    return now >= solCooldownUntil;
  }
  if (chain === 'bsc') {
    const bscReady = now >= bscCooldownUntil;
    const afterSolReady = lastSolAlertAt === 0 || now - lastSolAlertAt >= BSC_AFTER_SOL_DELAY_MS;
    return bscReady && afterSolReady;
  }
  return false;
}

function isGeckoCoolingDown() {
  return Date.now() < geckoCooldownUntil;
}

function cleanupSafetyCache(now) {
  for (const [k, v] of safetyCache.entries()) {
    if (now >= v.expiresAt) safetyCache.delete(k);
  }
}

// ---------------------------------------------------------------------------
// Telegram Sender
// ---------------------------------------------------------------------------
async function sendTelegramMessage(text, replyToMessageId = null) {
  const url = `https://api.telegram.org/bot${TELEGRAM_BOT_TOKEN}/sendMessage`;
  const payload = {
    chat_id: TELEGRAM_CHAT_ID,
    text,
    parse_mode: 'HTML',
    disable_web_page_preview: true,
  };

  if (replyToMessageId) {
    payload.reply_to_message_id = replyToMessageId;
    payload.allow_sending_without_reply = true;
  }

  try {
    const { data } = await publicHttp.post(url, payload);
    if (data?.ok && data.result?.message_id) {
      return data.result.message_id;
    }
    console.error(`[Telegram] Unexpected response: ${JSON.stringify(data)}`);
    return null;
  } catch (err) {
    const status = err.response?.status;
    const retryAfter = err.response?.data?.parameters?.retry_after;
    if (status === 429 && retryAfter) {
      console.warn(`[Telegram] Rate limited (429). Retry after ${retryAfter}s.`);
    } else {
      const desc = err.response?.data?.description || err.message;
      console.error(`[Telegram] sendMessage failed: ${status || ''} ${desc}`);
    }
    return null;
  }
}

// ---------------------------------------------------------------------------
// GeckoTerminal Helper (BSC only)
// ---------------------------------------------------------------------------
async function geckoGet(url, sourceLabel) {
  if (isGeckoCoolingDown()) return null;

  try {
    const { data } = await geckoHttp.get(url, { headers: GECKO_HEADERS });
    return data;
  } catch (err) {
    const status = err.response?.status;
    if (status === 429) {
      geckoCooldownUntil = Date.now() + GECKO_429_COOLDOWN_MS;
      console.warn(`[GeckoTerminal 429] Rate limit at ${sourceLabel}. Pausing for 120s.`);
      return null;
    }
    console.error(`[GeckoTerminal][${sourceLabel}] ${status || err.code || err.message}`);
    return null;
  }
}

// ---------------------------------------------------------------------------
// PumpPortal WebSocket (Solana Live Migrations — Free, No Key)
// ---------------------------------------------------------------------------
function connectPumpPortal() {
  if (isShuttingDown) return;

  if (!WebSocketImpl) {
    console.warn(
      '[PumpPortal] No WebSocket implementation found (use Node 22+ or install "ws"). Continuing with RugCheck + Jupiter only.'
    );
    return;
  }

  // Ensure strictly ONE active WebSocket connection at a time
  if (pumpWs) {
    try {
      pumpWs.close();
    } catch {}
    pumpWs = null;
  }

  const wsUrl = 'wss://pumpportal.fun/api/data';
  console.log(`[PumpPortal] Connecting to ${wsUrl}...`);

  try {
    const ws = new WebSocketImpl(wsUrl);
    pumpWs = ws;

    const handleOpen = () => {
      pumpReconnectDelayMs = 5000;
      console.log('[PumpPortal] Connected. Subscribing to migrate events...');
      try {
        ws.send(JSON.stringify({ method: 'subscribeMigration' }));
      } catch (err) {
        console.error(`[PumpPortal] Subscribe error: ${err.message}`);
      }
    };

    const handleMessage = (eventOrData) => {
      try {
        const raw = typeof eventOrData === 'string'
          ? eventOrData
          : eventOrData?.data !== undefined
            ? eventOrData.data
            : eventOrData?.toString?.();

        if (!raw) return;
        const msg = JSON.parse(raw.toString());

        const mint = msg?.mint || msg?.tokenAddress;
        if (!isValidSolanaMint(mint)) return;
        if (isIgnoredToken('solana', mint)) return;

        const key = normalizeKey('solana', mint);
        if (alertedContracts.has(key)) return;

        migrationCandidates.set(mint, {
          mint,
          symbol: msg?.symbol || '',
          name: msg?.name || '',
          poolAddress: msg?.pool || msg?.poolAddress || '',
          detectedAt: Date.now(),
          source: 'PumpPortal Migration',
        });

        // Keep memory bounded
        if (migrationCandidates.size > 200) {
          const oldestKey = migrationCandidates.keys().next().value;
          if (oldestKey) migrationCandidates.delete(oldestKey);
        }

        console.log(`[PumpPortal] Migration detected: ${mint}${msg?.symbol ? ` ($${msg.symbol})` : ''}`);
      } catch {
        // Ignore heartbeat/ack messages that are not JSON migrations
      }
    };

    const handleClose = () => {
      if (pumpWs === ws) pumpWs = null;
      if (isShuttingDown) return;
      console.warn(`[PumpPortal] Disconnected. Reconnecting in ${Math.round(pumpReconnectDelayMs / 1000)}s...`);
      clearTimeout(pumpReconnectTimer);
      pumpReconnectTimer = setTimeout(connectPumpPortal, pumpReconnectDelayMs);
      pumpReconnectDelayMs = Math.min(pumpReconnectDelayMs * 2, 60000);
    };

    const handleError = (err) => {
      const msg = err?.message || 'WebSocket error';
      console.error(`[PumpPortal] Error: ${msg}`);
    };

    if (typeof ws.addEventListener === 'function') {
      ws.addEventListener('open', handleOpen);
      ws.addEventListener('message', handleMessage);
      ws.addEventListener('close', handleClose);
      ws.addEventListener('error', handleError);
    } else if (typeof ws.on === 'function') {
      ws.on('open', handleOpen);
      ws.on('message', handleMessage);
      ws.on('close', handleClose);
      ws.on('error', handleError);
    }
  } catch (err) {
    console.error(`[PumpPortal] Failed to initialize WebSocket: ${err.message}`);
    clearTimeout(pumpReconnectTimer);
    pumpReconnectTimer = setTimeout(connectPumpPortal, pumpReconnectDelayMs);
    pumpReconnectDelayMs = Math.min(pumpReconnectDelayMs * 2, 60000);
  }
}

// ---------------------------------------------------------------------------
// Jupiter Price API (v3 — Keyless, up to 50 mints in ONE call)
// ---------------------------------------------------------------------------
async function fetchJupiterPricesBatch(mints) {
  const result = new Map();
  if (!Array.isArray(mints) || mints.length === 0) return result;

  const uniqueMints = [...new Set(mints)].filter(isValidSolanaMint).slice(0, MAX_JUP_BATCH_SIZE);
  if (uniqueMints.length === 0) return result;

  const url = `https://api.jup.ag/price/v3?ids=${encodeURIComponent(uniqueMints.join(','))}`;

  try {
    const { data } = await publicHttp.get(url);
    if (!data || typeof data !== 'object') return result;

    // Supports v3 ({ [mint]: { usdPrice, liquidity, createdAt, priceChange24h } }) and v2 ({ data: { [mint]: { price } } })
    const mapObj = data.data && typeof data.data === 'object' ? data.data : data;

    for (const mint of uniqueMints) {
      const entry = mapObj[mint];
      const usdPrice = Number(entry?.usdPrice ?? entry?.price);
      if (!Number.isFinite(usdPrice) || usdPrice <= 0) continue;

      result.set(mint, {
        usdPrice,
        liquidity: Number(entry?.liquidity) || 0,
        createdAtMs: parseTimestampMs(entry?.createdAt),
        priceChange24h: Number(entry?.priceChange24h) || 0,
      });
    }
  } catch (err) {
    const status = err.response?.status;
    console.error(`[Jupiter] Price batch failed: ${status || err.code || err.message}`);
  }

  return result;
}

// ---------------------------------------------------------------------------
// RugCheck APIs (Discovery + Full Safety Report)
// ---------------------------------------------------------------------------
function extractRugCheckItems(data, sourceName, outMap) {
  if (!Array.isArray(data)) return;

  for (const item of data) {
    const mint = item?.mint || item?.address || item?.id || item?.token?.mint;
    if (!isValidSolanaMint(mint)) continue;
    if (isIgnoredToken('solana', mint)) continue;

    const key = normalizeKey('solana', mint);
    if (alertedContracts.has(key)) continue;

    const existing = outMap.get(mint);
    const votes = Number(item?.vote_count ?? item?.votes ?? item?.upVotes ?? 0) || 0;
    const detectedAt = parseTimestampMs(
      item?.detectedAt ?? item?.createTime ?? item?.createdAt ?? item?.created_at
    );

    if (!existing) {
      outMap.set(mint, {
        mint,
        symbol: item?.symbol || item?.tokenMeta?.symbol || '',
        name: item?.name || item?.tokenMeta?.name || '',
        detectedAt,
        voteCount: votes,
        isMigrated: false,
        isTrending: sourceName === 'RugCheck Trending',
        source: sourceName,
      });
    } else {
      if (sourceName === 'RugCheck Trending') existing.isTrending = true;
      if (votes > existing.voteCount) existing.voteCount = votes;
      if (!existing.detectedAt && detectedAt) existing.detectedAt = detectedAt;
      if (!existing.symbol && item?.symbol) existing.symbol = item.symbol;
    }
  }
}

async function fetchRugCheckReport(mint) {
  const key = normalizeKey('solana', mint);
  const cached = safetyCache.get(key);
  if (cached && Date.now() < cached.expiresAt) {
    return cached.result;
  }

  try {
    const url = `https://api.rugcheck.xyz/v1/tokens/${encodeURIComponent(mint)}/report`;
    const { data } = await publicHttp.get(url);

    const risks = Array.isArray(data?.risks) ? data.risks : [];
    const dangerRisks = risks.filter(
      (r) => String(r?.level || '').toLowerCase() === 'danger'
    );

    if (dangerRisks.length > 0) {
      const names = dangerRisks.map((r) => r.name || 'danger').join(', ');
      console.log(`[Safety][SOL] Rejected ${mint}: RugCheck danger (${names})`);
      const fail = { safe: false, reason: `RugCheck danger: ${names}` };
      safetyCache.set(key, { result: fail, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
      return fail;
    }

    const supplyRaw = Number(data?.token?.supply) || 0;
    const decimals = Number(data?.token?.decimals);
    const totalSupply =
      supplyRaw > 0 && Number.isFinite(decimals) && decimals >= 0
        ? supplyRaw / 10 ** decimals
        : 0;

    const ok = {
      safe: true,
      symbol: data?.tokenMeta?.symbol || data?.fileMeta?.symbol || '',
      name: data?.tokenMeta?.name || data?.fileMeta?.name || '',
      totalMarketLiquidity: Number(data?.totalMarketLiquidity) || 0,
      detectedAtMs: parseTimestampMs(data?.detectedAt),
      totalSupply,
      totalHolders: Number(data?.totalHolders) || 0,
      score: Number(data?.score_normalised ?? data?.score) || 0,
      badge: 'RugCheck: SAFE (0 Danger Risks)',
    };

    safetyCache.set(key, { result: ok, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
    return ok;
  } catch (err) {
    const status = err.response?.status;
    console.error(`[RugCheck] Report failed for ${mint}: ${status || err.code || err.message}`);
    return { safe: false, reason: 'RugCheck unavailable' };
  }
}

// ---------------------------------------------------------------------------
// GoPlus Security (BNB / BSC)
// ---------------------------------------------------------------------------
async function verifyBscToken(address) {
  const lower = address.toLowerCase();
  const key = normalizeKey('bsc', address);
  const cached = safetyCache.get(key);
  if (cached && Date.now() < cached.expiresAt) {
    return cached.result;
  }

  try {
    const url = `https://api.gopluslabs.io/api/v1/token_security/56?contract_addresses=${encodeURIComponent(lower)}`;
    const { data } = await publicHttp.get(url);

    const info = data?.result?.[lower];
    if (!info) {
      console.log(`[Safety][BSC] Rejected ${address}: GoPlus returned no data.`);
      return { safe: false, reason: 'No GoPlus data' };
    }

    if (info.is_honeypot === '1' || info.cannot_sell_all === '1') {
      console.log(`[Safety][BSC] Rejected ${address}: honeypot / cannot sell.`);
      const fail = { safe: false, reason: 'Honeypot detected' };
      safetyCache.set(key, { result: fail, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
      return fail;
    }

    const buyTax = info.buy_tax === '' || info.buy_tax == null ? 0 : Number(info.buy_tax);
    const sellTax = info.sell_tax === '' || info.sell_tax == null ? 0 : Number(info.sell_tax);

    if (!Number.isFinite(buyTax) || !Number.isFinite(sellTax)) {
      return { safe: false, reason: 'Invalid tax fields' };
    }

    if (buyTax > MAX_BSC_TAX_RATIO || sellTax > MAX_BSC_TAX_RATIO) {
      console.log(
        `[Safety][BSC] Rejected ${address}: tax too high (${(buyTax * 100).toFixed(1)}% / ${(sellTax * 100).toFixed(1)}%).`
      );
      const fail = { safe: false, reason: 'Tax exceeds 5%' };
      safetyCache.set(key, { result: fail, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
      return fail;
    }

    const ok = {
      safe: true,
      badge: `GoPlus: SAFE (Tax ${(buyTax * 100).toFixed(1)}% / ${(sellTax * 100).toFixed(1)}%)`,
    };
    safetyCache.set(key, { result: ok, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
    return ok;
  } catch (err) {
    const status = err.response?.status;
    console.error(`[GoPlus] Failed for ${address}: ${status || err.code || err.message}`);
    return { safe: false, reason: 'GoPlus unavailable' };
  }
}

// ---------------------------------------------------------------------------
// Alert Formatting (English — Zero DexScreener Links)
// ---------------------------------------------------------------------------
function buildSolAlertMessage(c) {
  const symbol = escapeHtml(c.symbol || 'SOL');
  const name = escapeHtml(c.name || symbol);
  const ageLine = c.ageMinutes > 0 ? `${Math.round(c.ageMinutes)} min` : 'Recent Migration';

  return [
    '🟣🆓 <b>SOLANA FREE BACKUP ALERT!</b>',
    '',
    `🪙 <b>${name} ($${symbol})</b>`,
    `📝 <code>${c.address}</code>`,
    '',
    `💵 Price: <b>${formatPrice(c.entryPrice)}</b>`,
    `💧 Liquidity: <b>${formatUsd(c.liquidityUsd)}</b>`,
    `🏦 MCap/FDV: <b>${formatUsd(c.marketCap)}</b>`,
    `⏱ Age: <b>${ageLine}</b>`,
    `📡 Source: <b>${escapeHtml(c.source)}</b>`,
    `🛡 Security: <b>${escapeHtml(c.safetyBadge)}</b>`,
    '',
    `🔗 <a href="https://raydium.io/swap/?inputMint=sol&outputMint=${c.address}">Raydium</a> | <a href="https://jup.ag/swap/SOL-${c.address}">Jupiter</a> | <a href="https://pump.fun/coin/${c.address}">Pump.fun</a> | <a href="https://rugcheck.xyz/tokens/${c.address}">RugCheck</a> | <a href="${c.chartUrl}">GeckoTerminal</a>`,
  ].join('\n');
}

function buildBscAlertMessage(c) {
  const symbol = escapeHtml(c.symbol || 'TOKEN');
  const name = escapeHtml(c.name || symbol);

  return [
    '🟡🆓 <b>BNB FREE BACKUP ALERT!</b>',
    '',
    `🪙 <b>${name} ($${symbol})</b>`,
    `📝 <code>${c.address}</code>`,
    '',
    `💵 Price: <b>${formatPrice(c.entryPrice)}</b>`,
    `💧 Liquidity: <b>${formatUsd(c.liquidityUsd)}</b>`,
    `📊 1h Volume: <b>${formatUsd(c.volumeH1)}</b>`,
    `🏦 MCap/FDV: <b>${formatUsd(c.marketCap)}</b>`,
    `⏱ Age: <b>${Math.round(c.ageMinutes)} min</b>`,
    `🛡 Security: <b>${escapeHtml(c.safetyBadge)}</b>`,
    '',
    `🔗 <a href="https://pancakeswap.finance/swap?outputCurrency=${c.address}">PancakeSwap</a> | <a href="${c.chartUrl}">GeckoTerminal</a>`,
  ].join('\n');
}

// ---------------------------------------------------------------------------
// Solana Scan Cycle (every 95s — PumpPortal + RugCheck + Jupiter)
// ---------------------------------------------------------------------------
async function runSolanaScan() {
  if (isScanningSol || isPublishing) return;

  const now = Date.now();
  if (!canPublishChain('solana', now)) {
    return;
  }

  isScanningSol = true;

  try {
    cleanupSafetyCache(now);

    // Prune stale PumpPortal migrations (> 90 min old)
    for (const [mint, info] of migrationCandidates.entries()) {
      if (now - info.detectedAt > MIGRATION_TTL_MS || alertedContracts.has(normalizeKey('solana', mint))) {
        migrationCandidates.delete(mint);
      }
    }

    const candidates = new Map();

    // 1. Add recent PumpPortal migrations
    for (const [mint, m] of migrationCandidates.entries()) {
      if (alertedContracts.has(normalizeKey('solana', mint))) continue;
      candidates.set(mint, {
        mint,
        symbol: m.symbol,
        name: m.name,
        detectedAt: m.detectedAt,
        voteCount: 0,
        isMigrated: true,
        isTrending: false,
        source: m.source,
      });
    }

    // 2. Fetch RugCheck Trending & Recent
    const [trendingRes, recentRes] = await Promise.allSettled([
      publicHttp.get('https://api.rugcheck.xyz/v1/stats/trending'),
      publicHttp.get('https://api.rugcheck.xyz/v1/stats/recent'),
    ]);

    if (trendingRes.status === 'fulfilled') {
      extractRugCheckItems(trendingRes.value?.data, 'RugCheck Trending', candidates);
    } else {
      console.error(`[RugCheck] trending failed: ${trendingRes.reason?.message}`);
    }

    if (recentRes.status === 'fulfilled') {
      extractRugCheckItems(recentRes.value?.data, 'RugCheck Recent', candidates);
    } else {
      console.error(`[RugCheck] recent failed: ${recentRes.reason?.message}`);
    }

    const mintList = [...candidates.keys()].slice(0, MAX_JUP_BATCH_SIZE);
    if (mintList.length === 0) {
      console.log('[SOL Scan] No Solana candidates available yet.');
      return;
    }

    // 3. Batch-confirm live prices & liquidity via Jupiter Price API (ONE call)
    const jupPrices = await fetchJupiterPricesBatch(mintList);
    if (jupPrices.size === 0) {
      console.log('[SOL Scan] Jupiter returned no live prices for current candidates.');
      return;
    }

    // Filter & rank strongest candidates before calling full RugCheck reports
    const pricedCandidates = [];
    for (const mint of mintList) {
      const c = candidates.get(mint);
      const jup = jupPrices.get(mint);
      if (!c || !jup) continue;

      const createdAtMs = jup.createdAtMs || c.detectedAt || 0;
      const ageMinutes = createdAtMs > 0 ? (now - createdAtMs) / 60000 : -1;

      // Filter: 40-60 min age OR fresh PumpPortal migration (<= 60 min) with live liquidity
      const ageMatch =
        (ageMinutes >= MIN_AGE_MINUTES && ageMinutes <= MAX_AGE_MINUTES) ||
        (c.isMigrated && ageMinutes >= 0 && ageMinutes <= MAX_AGE_MINUTES);

      if (!ageMatch) continue;
      if (jup.liquidity > 0 && jup.liquidity < MIN_LIQUIDITY_USD) continue;

      // Strength score: trending + migration + liquidity + 24h momentum + votes
      const strength =
        (c.isTrending ? 50000 : 0) +
        (c.isMigrated ? 30000 : 0) +
        jup.liquidity +
        Math.max(0, jup.priceChange24h) * 200 +
        c.voteCount * 1000;

      pricedCandidates.push({
        ...c,
        entryPrice: jup.usdPrice,
        liquidityUsd: jup.liquidity,
        ageMinutes,
        strength,
      });
    }

    if (pricedCandidates.length === 0) {
      console.log(`[SOL Scan] Evaluated ${jupPrices.size} priced mints — none matched age/liquidity window.`);
      return;
    }

    // Sort strongest first
    pricedCandidates.sort((a, b) => b.strength - a.strength);

    // 4. Verify safety via RugCheck (up to 5 top candidates) and publish Top #1 SAFE
    const toCheck = pricedCandidates.slice(0, MAX_SOL_SAFETY_CHECKS_PER_CYCLE);
    for (const candidate of toCheck) {
      if (isPublishing || !canPublishChain('solana', Date.now())) return;

      const report = await fetchRugCheckReport(candidate.mint);
      if (!report.safe) continue;

      const finalLiquidity = Math.max(candidate.liquidityUsd, report.totalMarketLiquidity);
      if (finalLiquidity < MIN_LIQUIDITY_USD) {
        console.log(
          `[SOL Scan] Skipped ${candidate.mint}: liquidity too low ($${finalLiquidity.toFixed(0)}).`
        );
        continue;
      }

      const finalAgeMinutes =
        candidate.ageMinutes > 0
          ? candidate.ageMinutes
          : report.detectedAtMs > 0
            ? (Date.now() - report.detectedAtMs) / 60000
            : 0;

      const marketCap = report.totalSupply > 0 ? report.totalSupply * candidate.entryPrice : 0;

      const alertData = {
        chain: 'solana',
        address: candidate.mint,
        symbol: report.symbol || candidate.symbol || 'SOL',
        name: report.name || candidate.name || report.symbol || 'Solana Token',
        entryPrice: candidate.entryPrice,
        liquidityUsd: finalLiquidity,
        marketCap,
        ageMinutes: finalAgeMinutes,
        source: candidate.source,
        safetyBadge: report.badge,
        chartUrl: `https://www.geckoterminal.com/solana/tokens/${candidate.mint}`,
      };

      isPublishing = true;
      try {
        const messageId = await sendTelegramMessage(buildSolAlertMessage(alertData));
        if (!messageId) return;

        const key = normalizeKey('solana', candidate.mint);
        alertedContracts.add(key);
        migrationCandidates.delete(candidate.mint);

        trackedTokens.set(key, {
          key,
          chain: 'solana',
          address: candidate.mint,
          poolAddress: '',
          symbol: alertData.symbol,
          chartUrl: alertData.chartUrl,
          entryPrice: alertData.entryPrice,
          lastMilestone: 1,
          messageId,
          alertedAt: Date.now(),
        });

        lastSolAlertAt = Date.now();
        solCooldownUntil = lastSolAlertAt + CHAIN_COOLDOWN_MS;
        console.log(
          `[ALERT][SOL] Published $${alertData.symbol} (${alertData.address}). SOL cooldown 15m; BNB earliest in 7.5m.`
        );
        return;
      } finally {
        isPublishing = false;
      }
    }

    console.log('[SOL Scan] Top Solana candidates did not pass RugCheck/liquidity checks.');
  } catch (err) {
    console.error(`[SOL Scan error] ${err.message}`);
  } finally {
    isScanningSol = false;
  }
}

// ---------------------------------------------------------------------------
// BNB / BSC Scan Cycle (every 120s — GeckoTerminal + GoPlus)
// ---------------------------------------------------------------------------
function parseGeckoPools(responseData) {
  if (!responseData || !Array.isArray(responseData.data)) return [];

  const includedTokens = new Map();
  if (Array.isArray(responseData.included)) {
    for (const item of responseData.included) {
      if (item?.type === 'token' && item?.id) {
        includedTokens.set(item.id, item.attributes || {});
      }
    }
  }

  const pools = [];
  for (const pool of responseData.data) {
    const attrs = pool?.attributes;
    if (!attrs?.address) continue;

    const baseRelId = pool?.relationships?.base_token?.data?.id || '';
    const tokenMeta = includedTokens.get(baseRelId) || {};
    const addressFromId = baseRelId.startsWith('bsc_') ? baseRelId.slice(4) : '';
    const tokenAddress = tokenMeta.address || addressFromId;
    if (!tokenAddress || !/^0x[a-fA-F0-9]{40}$/.test(tokenAddress)) continue;

    const nameParts = String(attrs.name || '').split('/').map((s) => s.trim());
    const symbol = tokenMeta.symbol || nameParts[0] || 'TOKEN';
    const name = tokenMeta.name || symbol;

    pools.push({
      chain: 'bsc',
      poolAddress: attrs.address,
      address: tokenAddress,
      symbol,
      name,
      priceUsd: Number(attrs.base_token_price_usd) || 0,
      liquidityUsd: Number(attrs.reserve_in_usd) || 0,
      volumeH1: Number(attrs.volume_usd?.h1) || 0,
      txnsH1:
        (Number(attrs.transactions?.h1?.buys) || 0) +
        (Number(attrs.transactions?.h1?.sells) || 0),
      marketCap: Number(attrs.market_cap_usd ?? attrs.fdv_usd) || 0,
      createdAtMs: parseTimestampMs(attrs.pool_created_at),
      chartUrl: `https://www.geckoterminal.com/bsc/pools/${attrs.address}`,
    });
  }

  return pools;
}

async function runBscScan() {
  if (isScanningBsc || isPublishing) return;
  if (isGeckoCoolingDown()) {
    const secs = Math.ceil((geckoCooldownUntil - Date.now()) / 1000);
    console.log(`[BSC Scan] Skipping cycle (GeckoTerminal cooldown: ${secs}s left).`);
    return;
  }

  const now = Date.now();
  if (!canPublishChain('bsc', now)) {
    return;
  }

  isScanningBsc = true;

  try {
    cleanupSafetyCache(now);

    const trendingData = await geckoGet(
      'https://api.geckoterminal.com/api/v2/networks/bsc/trending_pools?include=base_token',
      'trending_pools'
    );
    if (isGeckoCoolingDown()) return;

    const newPoolsData = await geckoGet(
      'https://api.geckoterminal.com/api/v2/networks/bsc/new_pools?include=base_token',
      'new_pools'
    );
    if (isGeckoCoolingDown()) return;

    const allPools = [...parseGeckoPools(trendingData), ...parseGeckoPools(newPoolsData)];
    if (allPools.length === 0) {
      console.log('[BSC Scan] No pools returned from GeckoTerminal.');
      return;
    }

    // Keep highest-liquidity pool per token
    const bestByToken = new Map();
    for (const p of allPools) {
      if (isIgnoredToken('bsc', p.address)) continue;
      const key = normalizeKey('bsc', p.address);
      if (alertedContracts.has(key)) continue;

      const prev = bestByToken.get(key);
      if (!prev || p.liquidityUsd > prev.liquidityUsd) {
        bestByToken.set(key, { ...p, key });
      }
    }

    // Strict filter: 40-60 min age, liquidity >= $5k, 1h volume >= $15k
    const qualified = [];
    for (const pool of bestByToken.values()) {
      if (!pool.createdAtMs || pool.priceUsd <= 0) continue;

      const ageMinutes = (now - pool.createdAtMs) / 60000;
      if (
        ageMinutes >= MIN_AGE_MINUTES &&
        ageMinutes <= MAX_AGE_MINUTES &&
        pool.liquidityUsd >= MIN_LIQUIDITY_USD &&
        pool.volumeH1 >= MIN_VOLUME_H1_USD
      ) {
        qualified.push({ ...pool, ageMinutes });
      }
    }

    if (qualified.length === 0) {
      console.log(`[BSC Scan] Checked ${bestByToken.size} BSC tokens — none matched 40-60m criteria.`);
      return;
    }

    // Strongest first (highest 1h volume, then 1h txns, then liquidity)
    qualified.sort((a, b) => {
      if (b.volumeH1 !== a.volumeH1) return b.volumeH1 - a.volumeH1;
      if (b.txnsH1 !== a.txnsH1) return b.txnsH1 - a.txnsH1;
      return b.liquidityUsd - a.liquidityUsd;
    });

    const toCheck = qualified.slice(0, MAX_BSC_SAFETY_CHECKS_PER_CYCLE);
    for (const candidate of toCheck) {
      if (isPublishing || !canPublishChain('bsc', Date.now())) return;

      const safety = await verifyBscToken(candidate.address);
      if (!safety.safe) continue;

      const alertData = {
        ...candidate,
        entryPrice: candidate.priceUsd,
        safetyBadge: safety.badge,
      };

      isPublishing = true;
      try {
        const messageId = await sendTelegramMessage(buildBscAlertMessage(alertData));
        if (!messageId) return;

        alertedContracts.add(candidate.key);
        trackedTokens.set(candidate.key, {
          key: candidate.key,
          chain: 'bsc',
          address: candidate.address,
          poolAddress: candidate.poolAddress,
          symbol: candidate.symbol,
          chartUrl: candidate.chartUrl,
          entryPrice: candidate.priceUsd,
          lastMilestone: 1,
          messageId,
          alertedAt: Date.now(),
        });

        lastBscAlertAt = Date.now();
        bscCooldownUntil = lastBscAlertAt + CHAIN_COOLDOWN_MS;
        console.log(
          `[ALERT][BNB] Published $${candidate.symbol} (${candidate.address}). BNB cooldown 15m.`
        );
        return;
      } finally {
        isPublishing = false;
      }
    }

    console.log('[BSC Scan] Qualified BSC tokens did not pass GoPlus checks.');
  } catch (err) {
    console.error(`[BSC Scan error] ${err.message}`);
  } finally {
    isScanningBsc = false;
  }
}

// ---------------------------------------------------------------------------
// Multiplier Tracker (every 90s — ZERO requests when trackedTokens is empty)
// ---------------------------------------------------------------------------
async function runMultiplierTracker() {
  if (isTracking) return;
  if (trackedTokens.size === 0) return;

  isTracking = true;

  try {
    const now = Date.now();
    const solTokens = [];
    const bscTokens = [];

    for (const [key, token] of trackedTokens.entries()) {
      if (now - token.alertedAt >= MAX_TRACKED_AGE_MS) {
        trackedTokens.delete(key);
        continue;
      }
      if (token.chain === 'solana') solTokens.push(token);
      else if (token.chain === 'bsc') bscTokens.push(token);
    }

    // 1. Solana multiplier prices via Jupiter Price v3 (ONE batch call)
    if (solTokens.length > 0) {
      for (let i = 0; i < solTokens.length; i += MAX_JUP_BATCH_SIZE) {
        const chunk = solTokens.slice(i, i + MAX_JUP_BATCH_SIZE);
        const priceMap = await fetchJupiterPricesBatch(chunk.map((t) => t.address));

        for (const token of chunk) {
          const entry = priceMap.get(token.address);
          if (entry?.usdPrice) {
            await checkAndSendMilestone(token, entry.usdPrice);
          }
        }
      }
    }

    // 2. BNB multiplier prices via GeckoTerminal pools/multi (ONE batch call)
    if (bscTokens.length > 0 && !isGeckoCoolingDown()) {
      const withPools = bscTokens.filter((t) => t.poolAddress);
      for (let i = 0; i < withPools.length; i += MAX_GECKO_MULTI_BATCH) {
        if (isGeckoCoolingDown()) break;

        const chunk = withPools.slice(i, i + MAX_GECKO_MULTI_BATCH);
        const poolList = chunk.map((t) => t.poolAddress).join(',');
        const multiData = await geckoGet(
          `https://api.geckoterminal.com/api/v2/networks/bsc/pools/multi/${poolList}`,
          'pools/multi'
        );

        if (!multiData || !Array.isArray(multiData.data)) continue;

        const poolPrices = new Map();
        for (const pool of multiData.data) {
          const addr = pool?.attributes?.address?.toLowerCase();
          const price = Number(pool?.attributes?.base_token_price_usd);
          if (addr && Number.isFinite(price) && price > 0) {
            poolPrices.set(addr, price);
          }
        }

        for (const token of chunk) {
          const price = poolPrices.get(token.poolAddress.toLowerCase());
          if (price) {
            await checkAndSendMilestone(token, price);
          }
        }
      }
    }
  } catch (err) {
    console.error(`[Multiplier error] ${err.message}`);
  } finally {
    isTracking = false;
  }
}

async function checkAndSendMilestone(token, currentPrice) {
  if (!Number.isFinite(currentPrice) || currentPrice <= 0 || token.entryPrice <= 0) return;

  const ratio = currentPrice / token.entryPrice;
  let reached = null;

  for (const m of MILESTONES) {
    if (ratio >= m && m > token.lastMilestone) {
      reached = m;
    }
  }

  if (!reached) return;

  const icon = token.chain === 'solana' ? '🟣' : '🟡';
  const msg = [
    `${icon}🚀 <b>$${escapeHtml(token.symbol)}</b> just hit <b>${reached}x</b>!`,
    `📈 Current: <b>${formatPrice(currentPrice)}</b> (Entry: ${formatPrice(token.entryPrice)})`,
    `🔗 <a href="${token.chartUrl}">View Chart</a>`,
  ].join('\n');

  const sentId = await sendTelegramMessage(msg, token.messageId);
  if (sentId) {
    token.lastMilestone = reached;
    console.log(
      `[MULTIPLIER] $${token.symbol} (${token.chain.toUpperCase()}) hit ${reached}x (${ratio.toFixed(2)}x)`
    );
  }
}

// ---------------------------------------------------------------------------
// Start Services & Graceful Shutdown
// ---------------------------------------------------------------------------
connectPumpPortal();

const solTimer = setInterval(runSolanaScan, SOL_SCAN_INTERVAL_MS);
const bscTimer = setInterval(runBscScan, BSC_SCAN_INTERVAL_MS);
const multiplierTimer = setInterval(runMultiplierTracker, MULTIPLIER_INTERVAL_MS);

// Initial staggered starts so logs and requests stay clean
setTimeout(runSolanaScan, 8000);
setTimeout(runBscScan, 20000);

function shutdown(signal) {
  console.log(`[Shutdown] Received ${signal}. Closing cleanly...`);
  isShuttingDown = true;
  clearInterval(solTimer);
  clearInterval(bscTimer);
  clearInterval(multiplierTimer);
  clearTimeout(pumpReconnectTimer);

  if (pumpWs) {
    try {
      pumpWs.close();
    } catch {}
    pumpWs = null;
  }

  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 5000).unref();
}

process.on('SIGINT', () => shutdown('SIGINT'));
process.on('SIGTERM', () => shutdown('SIGTERM'));

console.log(
  '[Started] Zero-DexScreener Dual-Chain Backup Bot | SOL: PumpPortal+RugCheck+Jupiter (95s) | BSC: GeckoTerminal+GoPlus (120s) | Multipliers: 90s'
);
