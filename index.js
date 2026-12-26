const dns = require('dns');
dns.setDefaultResultOrder('ipv4first');

const http = require('http');
const axios = require('axios');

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
const SCAN_INTERVAL_MS = 95 * 1000; // 95 seconds (anti-429)
const MULTIPLIER_INTERVAL_MS = 90 * 1000; // 90 seconds
const DEX_429_COOLDOWN_MS = 120 * 1000; // 120 seconds pause on 429
const MAX_DEX_BATCH_SIZE = 30; // Max 30 addresses in ONE DexScreener call
const MAX_JUP_BATCH_SIZE = 50; // Jupiter Price API v3 max batch size

const MIN_AGE_MINUTES = 40;
const MAX_AGE_MINUTES = 60;
const MIN_LIQUIDITY_USD = 5000;
const MIN_VOLUME_H1_USD = 15000;
const MAX_BSC_TAX_RATIO = 0.05; // 5% max buy/sell tax

const CHAIN_COOLDOWN_MS = 15 * 60 * 1000; // 15 min cooldown per chain
const BSC_AFTER_SOL_DELAY_MS = 450 * 1000; // 7.5 min minimum after Solana alert
const MAX_TRACKED_AGE_MS = 24 * 60 * 60 * 1000; // Prune tracked tokens after 24h
const SAFETY_CACHE_TTL_MS = 20 * 60 * 1000; // Avoid re-querying unsafe tokens

const MILESTONES = [1.5, 2, 3, 5, 10, 15, 20, 25, 50, 100, 250, 500, 1000];

const DEX_HEADERS = {
  'User-Agent':
    'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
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
const alertedContracts = new Set(); // Deduplication store
const trackedTokens = new Map(); // Map<key, TrackedToken>
const safetyCache = new Map(); // Map<key, { result, expiresAt }>

let dexCooldownUntil = 0;
let solCooldownUntil = 0;
let bscCooldownUntil = 0;
let lastSolAlertAt = 0;
let lastBscAlertAt = 0;
let searchToggle = 0; // Alternates between pumpswap (Solana) and pancakeswap (BNB)
let isScanning = false;
let isTracking = false;

// ---------------------------------------------------------------------------
// HTTP Keep-Alive Server for Render
// ---------------------------------------------------------------------------
const server = http.createServer((req, res) => {
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('OK');
});

server.listen(PORT, () => {
  console.log(`[Server] Keep-alive server listening on port ${PORT}`);
});

// ---------------------------------------------------------------------------
// Axios Clients
// ---------------------------------------------------------------------------
const dexHttp = axios.create({
  timeout: 15000,
  headers: DEX_HEADERS,
});

const publicHttp = axios.create({
  timeout: 15000,
  headers: {
    Accept: 'application/json',
    'User-Agent': DEX_HEADERS['User-Agent'],
  },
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
  if (!Number.isFinite(n) || n <= 0) return '$0';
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

function formatMilestone(m) {
  return Number.isInteger(m) ? `${m}x` : `${m}x`;
}

function isDexCoolingDown() {
  return Date.now() < dexCooldownUntil;
}

function triggerDexCooldown(source) {
  dexCooldownUntil = Date.now() + DEX_429_COOLDOWN_MS;
  console.warn(
    `[DexScreener 429] Hit rate limit at ${source}. Pausing all DexScreener calls for 120s.`
  );
}

/**
 * Safe wrapper for all DexScreener GET requests with browser headers and 429 backoff.
 */
async function dexGet(url, sourceLabel) {
  if (isDexCoolingDown()) {
    return null;
  }

  try {
    const { data } = await dexHttp.get(url, { headers: DEX_HEADERS });
    return data;
  } catch (err) {
    const status = err.response?.status;
    if (status === 429) {
      triggerDexCooldown(sourceLabel);
      return null;
    }
    console.error(`[DexScreener][${sourceLabel}] ${status || err.code || err.message}`);
    return null;
  }
}

/**
 * Sends a Telegram HTML message and returns message_id on success (or null on failure).
 */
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
// Free Safety & Price Confirmation APIs
// ---------------------------------------------------------------------------

/**
 * Batch fetches Solana prices from Jupiter Price API v3 (keyless, up to 50 mints).
 * Returns Map<mint, usdPrice>.
 */
async function fetchJupiterPricesBatch(mints) {
  const prices = new Map();
  if (!Array.isArray(mints) || mints.length === 0) return prices;

  const uniqueMints = [...new Set(mints)].slice(0, MAX_JUP_BATCH_SIZE);
  const url = `https://api.jup.ag/price/v3?ids=${encodeURIComponent(uniqueMints.join(','))}`;

  try {
    const { data } = await publicHttp.get(url);
    if (!data || typeof data !== 'object') return prices;

    // Supports Price v3 ({ [mint]: { usdPrice } }) and legacy v2 ({ data: { [mint]: { price } } })
    const sourceObj = data.data && typeof data.data === 'object' ? data.data : data;

    for (const mint of uniqueMints) {
      const entry = sourceObj[mint];
      const price = Number(entry?.usdPrice ?? entry?.price);
      if (Number.isFinite(price) && price > 0) {
        prices.set(mint, price);
      }
    }
  } catch (err) {
    const status = err.response?.status;
    console.error(`[Jupiter] Price batch failed: ${status || err.code || err.message}`);
  }

  return prices;
}

/**
 * Confirms Solana token price via Jupiter and verifies RugCheck has no "danger" risk.
 */
async function verifySolanaToken(mint) {
  const key = normalizeKey('solana', mint);
  const cached = safetyCache.get(key);
  if (cached && Date.now() < cached.expiresAt) {
    return cached.result;
  }

  // 1. Confirm price via Jupiter Price API
  const jupPrices = await fetchJupiterPricesBatch([mint]);
  const jupPrice = jupPrices.get(mint);
  if (!jupPrice || !Number.isFinite(jupPrice) || jupPrice <= 0) {
    console.log(`[Safety][SOL] Rejected ${mint}: price not confirmed by Jupiter.`);
    const fail = { safe: false, reason: 'No Jupiter price' };
    safetyCache.set(key, { result: fail, expiresAt: Date.now() + 5 * 60 * 1000 });
    return fail;
  }

  // 2. Check RugCheck summary for any "danger" risk
  try {
    const url = `https://api.rugcheck.xyz/v1/tokens/${encodeURIComponent(mint)}/report/summary`;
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

    const ok = {
      safe: true,
      confirmedPrice: jupPrice,
      badge: 'RugCheck: SAFE (0 Danger Risks)',
    };
    safetyCache.set(key, { result: ok, expiresAt: Date.now() + SAFETY_CACHE_TTL_MS });
    return ok;
  } catch (err) {
    const status = err.response?.status;
    console.error(`[RugCheck] Failed for ${mint}: ${status || err.code || err.message}`);
    return { safe: false, reason: 'RugCheck unavailable' };
  }
}

/**
 * Verifies BNB token safety via GoPlus Security API:
 * rejects honeypots or buy/sell taxes above 5%.
 */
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
        `[Safety][BSC] Rejected ${address}: high tax (${(buyTax * 100).toFixed(1)}% / ${(sellTax * 100).toFixed(1)}%).`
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
// Alert Formatting
// ---------------------------------------------------------------------------
function buildAlertMessage(candidate, safetyBadge) {
  const isSol = candidate.chain === 'solana';
  const symbol = escapeHtml(candidate.symbol);
  const name = escapeHtml(candidate.name || candidate.symbol);
  const ca = candidate.address;

  const header = isSol
    ? '🟣🆓 <b>SOLANA FREE BACKUP ALERT!</b>'
    : '🟡🆓 <b>BNB FREE BACKUP ALERT!</b>';

  const linksLine = isSol
    ? `<a href="https://raydium.io/swap/?inputMint=sol&outputMint=${ca}">Raydium</a> | <a href="https://jup.ag/swap/SOL-${ca}">Jupiter</a> | <a href="https://pump.fun/coin/${ca}">Pump.fun</a> | <a href="${candidate.dexUrl}">DexScreener</a>`
    : `<a href="https://pancakeswap.finance/swap?outputCurrency=${ca}">PancakeSwap</a> | <a href="${candidate.dexUrl}">DexScreener</a>`;

  return [
    header,
    '',
    `🪙 <b>${name} ($${symbol})</b>`,
    `📝 <code>${ca}</code>`,
    '',
    `💵 Price: <b>${formatPrice(candidate.entryPrice)}</b>`,
    `💧 Liquidity: <b>${formatUsd(candidate.liquidityUsd)}</b>`,
    `📊 1h Volume: <b>${formatUsd(candidate.volumeH1)}</b>`,
    `🏦 MCap/FDV: <b>${formatUsd(candidate.marketCap)}</b>`,
    `⏱ Age: <b>${Math.round(candidate.ageMinutes)} min</b>`,
    `🛡 Security: <b>${escapeHtml(safetyBadge)}</b>`,
    '',
    `🔗 ${linksLine}`,
  ].join('\n');
}

// ---------------------------------------------------------------------------
// Cooldown / Rotation Rules
// ---------------------------------------------------------------------------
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

// ---------------------------------------------------------------------------
// Candidate Collection & Main Scan Cycle (every 95 seconds)
// ---------------------------------------------------------------------------
function collectAddressesFromList(items, targetMap) {
  if (!Array.isArray(items)) return;

  for (const item of items) {
    const chain = item?.chainId;
    const address = item?.tokenAddress;
    if ((chain !== 'solana' && chain !== 'bsc') || typeof address !== 'string') continue;
    if (isIgnoredToken(chain, address)) continue;

    const key = normalizeKey(chain, address);
    if (alertedContracts.has(key)) continue;

    if (!targetMap.has(key)) {
      targetMap.set(key, { chain, address, priority: 1 });
    }
  }
}

async function runMainScan() {
  if (isScanning) return;
  if (isDexCoolingDown()) {
    const secsLeft = Math.ceil((dexCooldownUntil - Date.now()) / 1000);
    console.log(`[Scan] Skipping cycle (DexScreener cooldown: ${secsLeft}s left).`);
    return;
  }

  const now = Date.now();
  const solAllowed = canPublishChain('solana', now);
  const bscAllowed = canPublishChain('bsc', now);

  if (!solAllowed && !bscAllowed) {
    console.log('[Scan] Both chains are in cooldown. Skipping DexScreener calls.');
    return;
  }

  isScanning = true;

  try {
    // Cleanup expired safety cache entries
    for (const [k, v] of safetyCache.entries()) {
      if (now >= v.expiresAt) safetyCache.delete(k);
    }

    const candidatesMap = new Map();

    // 1. Latest Token Profiles
    const profiles = await dexGet(
      'https://api.dexscreener.com/token-profiles/latest/v1',
      'token-profiles'
    );
    if (isDexCoolingDown()) return;
    collectAddressesFromList(profiles, candidatesMap);

    // 2. Latest Token Boosts
    const boosts = await dexGet(
      'https://api.dexscreener.com/token-boosts/latest/v1',
      'token-boosts'
    );
    if (isDexCoolingDown()) return;
    collectAddressesFromList(boosts, candidatesMap);

    // 3. Alternating search: pumpswap (Solana) / pancakeswap (BNB)
    const searchQuery = searchToggle % 2 === 0 ? 'pumpswap' : 'pancakeswap';
    searchToggle += 1;

    const searchData = await dexGet(
      `https://api.dexscreener.com/latest/dex/search?q=${searchQuery}`,
      `search-${searchQuery}`
    );
    if (isDexCoolingDown()) return;

    if (Array.isArray(searchData?.pairs)) {
      for (const pair of searchData.pairs) {
        const chain = pair?.chainId;
        const address = pair?.baseToken?.address;
        if ((chain !== 'solana' && chain !== 'bsc') || !address) continue;
        if (isIgnoredToken(chain, address)) continue;

        const key = normalizeKey(chain, address);
        if (alertedContracts.has(key)) continue;

        const ageMin = pair.pairCreatedAt ? (now - Number(pair.pairCreatedAt)) / 60000 : -1;
        const liq = Number(pair.liquidity?.usd) || 0;
        const volH1 = Number(pair.volume?.h1) || 0;

        // Prioritize tokens near the 40-60 min window inside the 30-address batch
        let priority = 0;
        if (ageMin >= MIN_AGE_MINUTES && ageMin <= MAX_AGE_MINUTES && liq >= MIN_LIQUIDITY_USD) {
          priority = 4;
        } else if (ageMin >= 30 && ageMin <= 75 && liq >= MIN_LIQUIDITY_USD) {
          priority = 3;
        } else if (volH1 >= MIN_VOLUME_H1_USD) {
          priority = 2;
        } else {
          priority = 1;
        }

        const existing = candidatesMap.get(key);
        if (!existing || priority > existing.priority) {
          candidatesMap.set(key, { chain, address, priority });
        }
      }
    }

    // Filter to allowed chains only before filling the strict 30-address batch
    const eligibleAddresses = [...candidatesMap.values()]
      .filter((c) => (c.chain === 'solana' ? solAllowed : bscAllowed))
      .sort((a, b) => b.priority - a.priority)
      .slice(0, MAX_DEX_BATCH_SIZE)
      .map((c) => c.address);

    if (eligibleAddresses.length === 0) {
      console.log('[Scan] No eligible candidate addresses found this cycle.');
      return;
    }

    // 4. STRICT SINGLE BATCH REQUEST (up to 30 Solana + BNB tokens combined)
    const batchUrl = `https://api.dexscreener.com/latest/dex/tokens/${eligibleAddresses.join(',')}`;
    const batchData = await dexGet(batchUrl, 'batch-tokens');
    if (!batchData || !Array.isArray(batchData.pairs) || batchData.pairs.length === 0) {
      return;
    }

    // Select the highest-liquidity pair per token
    const bestPairs = new Map();
    for (const pair of batchData.pairs) {
      const chain = pair?.chainId;
      const address = pair?.baseToken?.address;
      if ((chain !== 'solana' && chain !== 'bsc') || !address) continue;
      if (isIgnoredToken(chain, address)) continue;

      const key = normalizeKey(chain, address);
      if (alertedContracts.has(key)) continue;

      const liq = Number(pair.liquidity?.usd) || 0;
      const existing = bestPairs.get(key);
      if (!existing || liq > (Number(existing.liquidity?.usd) || 0)) {
        bestPairs.set(key, pair);
      }
    }

    // Apply Age (40-60 min), Liquidity (>= $5k), Volume h1 (>= $15k) filters
    const qualified = [];
    for (const [key, pair] of bestPairs.entries()) {
      const chain = pair.chainId;
      if (!canPublishChain(chain, now)) continue;

      const createdAt = Number(pair.pairCreatedAt);
      if (!Number.isFinite(createdAt) || createdAt <= 0) continue;

      const ageMinutes = (now - createdAt) / 60000;
      const liquidityUsd = Number(pair.liquidity?.usd) || 0;
      const volumeH1 = Number(pair.volume?.h1) || 0;
      const priceUsd = Number(pair.priceUsd) || 0;

      if (
        ageMinutes >= MIN_AGE_MINUTES &&
        ageMinutes <= MAX_AGE_MINUTES &&
        liquidityUsd >= MIN_LIQUIDITY_USD &&
        volumeH1 >= MIN_VOLUME_H1_USD &&
        priceUsd > 0
      ) {
        const txnsH1 = (Number(pair.txns?.h1?.buys) || 0) + (Number(pair.txns?.h1?.sells) || 0);
        const rawUrl =
          typeof pair.url === 'string' && pair.url.startsWith('http')
            ? pair.url
            : `https://dexscreener.com/${chain}/${pair.baseToken.address}`;

        qualified.push({
          key,
          chain,
          address: pair.baseToken.address,
          symbol: pair.baseToken.symbol || 'UNKNOWN',
          name: pair.baseToken.name || pair.baseToken.symbol || 'Unknown',
          priceUsd,
          liquidityUsd,
          volumeH1,
          txnsH1,
          marketCap: Number(pair.marketCap ?? pair.fdv) || 0,
          ageMinutes,
          dexUrl: rawUrl,
        });
      }
    }

    if (qualified.length === 0) {
      console.log(`[Scan] Checked ${bestPairs.size} tokens — none matched 40-60m criteria.`);
      return;
    }

    // Sort by preferred rotation chain first (when both eligible), then highest volume.h1 & txns
    const preferSolana = lastSolAlertAt <= lastBscAlertAt;
    qualified.sort((a, b) => {
      if (solAllowed && bscAllowed && a.chain !== b.chain) {
        return a.chain === (preferSolana ? 'solana' : 'bsc') ? -1 : 1;
      }
      if (b.volumeH1 !== a.volumeH1) return b.volumeH1 - a.volumeH1;
      if (b.txnsH1 !== a.txnsH1) return b.txnsH1 - a.txnsH1;
      return b.liquidityUsd - a.liquidityUsd;
    });

    // Pick ONLY #1 safe trending token
    for (const candidate of qualified) {
      const safety =
        candidate.chain === 'solana'
          ? await verifySolanaToken(candidate.address)
          : await verifyBscToken(candidate.address);

      if (!safety.safe) continue;

      candidate.entryPrice =
        candidate.chain === 'solana' && safety.confirmedPrice
          ? safety.confirmedPrice
          : candidate.priceUsd;

      const message = buildAlertMessage(candidate, safety.badge);
      const messageId = await sendTelegramMessage(message);

      if (!messageId) return;

      // Save to deduplication set & multiplier tracker
      alertedContracts.add(candidate.key);
      trackedTokens.set(candidate.key, {
        key: candidate.key,
        chain: candidate.chain,
        address: candidate.address,
        symbol: candidate.symbol,
        dexUrl: candidate.dexUrl,
        entryPrice: candidate.entryPrice,
        lastMilestone: 1,
        messageId,
        alertedAt: Date.now(),
      });

      // Apply 15-minute cooldown for the published chain
      if (candidate.chain === 'solana') {
        lastSolAlertAt = Date.now();
        solCooldownUntil = lastSolAlertAt + CHAIN_COOLDOWN_MS;
        console.log(
          `[ALERT][SOL] Published $${candidate.symbol} (${candidate.address}). SOL cooldown 15m; BNB earliest in 7.5m.`
        );
      } else {
        lastBscAlertAt = Date.now();
        bscCooldownUntil = lastBscAlertAt + CHAIN_COOLDOWN_MS;
        console.log(
          `[ALERT][BNB] Published $${candidate.symbol} (${candidate.address}). BNB cooldown 15m.`
        );
      }

      // Stop immediately after posting Top #1
      return;
    }

    console.log(`[Scan] ${qualified.length} qualified token(s) failed safety checks.`);
  } catch (err) {
    console.error(`[Scan error] ${err.message}`);
  } finally {
    isScanning = false;
  }
}

// ---------------------------------------------------------------------------
// Multiplier Tracker (every 90 seconds — ZERO calls when empty)
// ---------------------------------------------------------------------------
async function runMultiplierTracker() {
  if (isTracking) return;

  // STRICT RULE: Stop immediately and NEVER hit DexScreener/Jupiter if empty
  if (trackedTokens.size === 0) {
    return;
  }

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

    if (solTokens.length === 0 && bscTokens.length === 0) {
      return;
    }

    // 1. Solana prices via Jupiter Price API v3 (batched, up to 50 mints)
    if (solTokens.length > 0) {
      const solMints = solTokens.map((t) => t.address);
      for (let i = 0; i < solMints.length; i += MAX_JUP_BATCH_SIZE) {
        const chunk = solMints.slice(i, i + MAX_JUP_BATCH_SIZE);
        const priceMap = await fetchJupiterPricesBatch(chunk);

        for (const token of solTokens) {
          const currentPrice = priceMap.get(token.address);
          if (currentPrice) {
            await checkAndSendMilestone(token, currentPrice);
          }
        }
      }
    }

    // 2. BNB prices via DexScreener STRICT Batch API (up to 30 addresses)
    if (bscTokens.length > 0 && !isDexCoolingDown()) {
      for (let i = 0; i < bscTokens.length; i += MAX_DEX_BATCH_SIZE) {
        if (isDexCoolingDown()) break;

        const chunk = bscTokens.slice(i, i + MAX_DEX_BATCH_SIZE);
        const addrList = chunk.map((t) => t.address).join(',');
        const batchData = await dexGet(
          `https://api.dexscreener.com/latest/dex/tokens/${addrList}`,
          'multiplier-bsc-batch'
        );

        if (!batchData || !Array.isArray(batchData.pairs)) continue;

        const bestPrices = new Map();
        for (const pair of batchData.pairs) {
          if (pair?.chainId !== 'bsc' || !pair.baseToken?.address) continue;
          const lower = pair.baseToken.address.toLowerCase();
          const liq = Number(pair.liquidity?.usd) || 0;
          const price = Number(pair.priceUsd) || 0;
          if (price <= 0) continue;

          const prev = bestPrices.get(lower);
          if (!prev || liq > prev.liq) {
            bestPrices.set(lower, { price, liq });
          }
        }

        for (const token of chunk) {
          const hit = bestPrices.get(token.address.toLowerCase());
          if (hit) {
            await checkAndSendMilestone(token, hit.price);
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
    `${icon}🚀 <b>$${escapeHtml(token.symbol)}</b> just hit <b>${formatMilestone(reached)}</b>!`,
    `📈 Current: <b>${formatPrice(currentPrice)}</b> (Entry: ${formatPrice(token.entryPrice)})`,
    `🔗 <a href="${token.dexUrl}">View Chart</a>`,
  ].join('\n');

  const sentId = await sendTelegramMessage(msg, token.messageId);
  if (sentId) {
    token.lastMilestone = reached;
    console.log(
      `[MULTIPLIER] $${token.symbol} (${token.chain.toUpperCase()}) hit ${formatMilestone(reached)} (${ratio.toFixed(2)}x)`
    );
  }
}

// ---------------------------------------------------------------------------
// Start Loops & Graceful Shutdown
// ---------------------------------------------------------------------------
const scanTimer = setInterval(runMainScan, SCAN_INTERVAL_MS);
const multiplierTimer = setInterval(runMultiplierTracker, MULTIPLIER_INTERVAL_MS);

// Run first scan after a short 5-second startup delay
setTimeout(runMainScan, 5000);

function shutdown(signal) {
  console.log(`[Shutdown] Received ${signal}. Closing gracefully...`);
  clearInterval(scanTimer);
  clearInterval(multiplierTimer);
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 5000).unref();
}

process.on('SIGINT', () => shutdown('SIGINT'));
process.on('SIGTERM', () => shutdown('SIGTERM'));

console.log(
  `[Started] Free Dual Backup Bot | Scan: 95s | Multiplier: 90s | Cooldown: 15m/chain (BNB +7.5m after SOL)`
);
