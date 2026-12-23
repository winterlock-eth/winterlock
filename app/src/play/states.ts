// The named states of the play page, and the screens to jump to. A state starts from an empty
// browser: `seed` writes its storage (the password, records, settings) and the stand-ins' data
// before the app opens at `route`; `then` runs once the app shows, for what only a click or a site
// reaches. To add one, add an entry: world.ts has the sample data and the seeds.

import { encodeFunctionData, maxUint256, parseAbi, parseEther, toHex } from 'viem'
import { MULTICALL3, chainById } from '../lib/chains'
import { lock } from '../lib/vault'
import { UNISWAP, activeTabAt, browserAllows, siteAsks } from './chrome'
import { STAND_IN_NETWORKS } from '../lib/site-chains'
import { enqueue } from '../lib/dapp-ext'
import { addSafe } from '../lib/safe-list'
import { hideSafe, renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { hideToken } from '../lib/hidden-tokens'
import { SAFE_SERVICE_ID, setServiceOn } from '../lib/services'
import { putSetting } from '../lib/db'
import { ALL_SIGN_SAFE, BOB, CAROL, CHAIN, FROST, NOT_LISTED, OWNER, PAYEE, SAFE, SHIB, SITE, SPAM, USDC, USDT, WAITING_HASH, WALLET, WETH, type World, book, checkStalls, history, holds, longAmounts, password, pricedAsMainnet, safes, sampleAccount, settings, shibIn, site, spamTokens, usdtFromOutside, waiting, walletCreated, walletHistory, walletSwap } from './world'
// Activity's states (world.ts): imported apart, to keep the lines above as they were
import { waitingSigned, walletCalls } from './world'
// what waits (design/components.css, 51): imported apart, as Activity's
import type { Address } from 'viem'
import { ext } from '../lib/extension'
import { WAITING_MESSAGE, watchList } from '../lib/waiting-badge'
import { moreTokens, treasuryWaiting } from './world'
// all networks to see, one network to act (#195): imported apart, as Activity's
import { NETWORKS_STAND_IN, keepSafeNetworks } from '../lib/account-networks'
import { PROPOSER, holdsOn, standsOn } from './world'
// Activity across networks (#195): imported apart, as the lines above
import { getAddress } from 'viem'
import { L2_TOKENS, networksHistory } from './world'
// A stablecoin's week on its token's page (Max, 15 Dec): imported apart, as the lines above
import { putRange } from '../lib/prices'
// Home's block across networks (#195): imported apart, as the lines above
import { setting } from '../lib/db'
import type { JoinedSafe } from '../lib/safe-list'
import { safeTx } from '../lib/safe'
import { safeTxHashOf } from '../../test/chain-stand-in'
import { listing } from '../../test/queue-stand-in'
// A team Safe's Activity across networks (Q130): imported apart, as the lines above
import { keccak256, parseUnits, toBytes } from 'viem'
// A transaction's details (design/components.css, 52): imported apart, as the lines above
import { padHex, toEventSelector, zeroAddress } from 'viem'
import { safeTxData } from '../lib/confirmations'
import { fromService } from '../lib/safe'
import { THIRD_OWNER } from './world'
// Send through the catalog's port (play/catalog-send.tsx): imported apart, as the lines above
import { ENS_GATEWAYS_ID } from '../lib/services'
import { DAVE, SWAP_ROUTER } from './world'
// What follows the signature (screens/send-result.tsx): imported apart, as the lines above
import type { Hex } from 'viem'
import { LOW_GAS_KEY, STAND_IN_KEY, type StandIn } from './catalog-send'
import { type FlatAsk, type SiteTx, lowEth } from '../lib/flat-dapps'
// the flat wallet's site requests in our design (screens/flat-sites.tsx): imported apart, as the lines above
import { hashMessage } from 'viem'
import { type FlatQuote, withFlatRefund } from '../lib/flat-relay'
import type { FlatConnection } from '../screens/flat-sites'
import { LOW_ETH } from '../lib/flat-relay'
import { SITE_CONTRACT } from './world'
import { putBookEntry } from '../lib/recipients'
// A shared Safe's send beside the wallet's (Q300): apart, as the lines above
import { toService } from '../lib/safe'
import { TEAM_STAND_IN_KEY } from './catalog-send'
// Send's hold and review options (Q168, Q174): apart, as the lines above
// Security, from the bar's menu (screens/security.tsx): apart, as the lines above
import { SECURITY_STATES } from './states-security'
// Adding a Safe, from the switcher's menu (screens/join.tsx): apart, as the lines above
import { CHECK_STATES } from './states-check'
import { JOIN_STATES } from './states-join'
// The shared Safe: its signers with their kinds (Q235, decided A), stand-ins until the wallet reads them (S4)
import { TEAM_LOOK_STATES } from './states-team'
// The welcome's side doors and what each path ends on (Max, 18 Dec): apart, as the lines above
import { WELCOME_STATES } from './states-welcome'
// Unlocking with a passkey, 1B and 2A6 (#114): apart, as the lines above
import { PASSKEY_STATES } from './states-passkey'
// The submitting strip under the site bar (Copy 2A; #364): apart, as the lines above
import { STRIP_STATES } from './states-strip'
// The payment's end, tries for the open decisions: apart, as the lines above
// The options for the Safe's screens, tries for the open decisions: apart, as the lines above
import { SAFE_TRY_STATES } from './states-safe-tries'
import { PAY_TRY_STATES } from './states-pay-tries'
// Creating a wallet, the lock's change back to a password and a message under a passkey: apart, as the lines above
import { SETUP_STEP_STATES } from './states-setup-steps'
// The flat wallet's Activity, ours over what the wallet reads (#336): apart, as the lines above
import { FLAT_ACTIVITY_STATES } from './states-flat-activity'
// A vote the RPC endpoint couldn't check on the waiting list (#321): apart, as the lines above
import { contractSignature } from '../lib/safe'
// A shared Safe's review: a call to itself, handed in behind an earlier one, a vote's answer lost (Q300): apart, as the lines above
import { postConfirmation, queuesFor } from '../lib/queues'
import type { TxActions } from '../screens/transaction'
import { TX_ACTS } from './catalog-send'
import { FeeMovedError, type TeamProposal } from '../lib/team-send'
import { TEAMMATE, WAITING, WAITING_USDC_HASH } from './world'
// Loading placeholders and the quiet refresh (design/components.css, 59): apart, as the lines above
import { toFunctionSelector } from 'viem'
import { ENS_RESOLVER } from '../lib/ens'

export interface State {
  id: string
  label: string
  route: string
  seed?: (db: IDBDatabase, w: World) => Promise<void>
  then?: (w: World) => Promise<void>
}

/** Typed data a site asks to sign: EIP-712's own example, on the sample chain. */
const MAIL = {
  types: {
    EIP712Domain: [
      { name: 'name', type: 'string' },
      { name: 'version', type: 'string' },
      { name: 'chainId', type: 'uint256' },
      { name: 'verifyingContract', type: 'address' },
    ],
    Person: [
      { name: 'name', type: 'string' },
      { name: 'wallet', type: 'address' },
    ],
    Mail: [
      { name: 'from', type: 'Person' },
      { name: 'to', type: 'Person' },
      { name: 'contents', type: 'string' },
    ],
  },
  primaryType: 'Mail',
  domain: { name: 'Ether Mail', version: '1', chainId: CHAIN, verifyingContract: '0xCcCCccccCCCCcCCCCCCcCcCccCcCCCcCcccccccC' },
  message: {
    from: { name: 'Cow', wallet: '0xCD2a3d9F938E13CD947Ec05AbC7FE734Df8DD826' },
    to: { name: 'Bob', wallet: '0xbBbBBBBbbBBBbbbBbbBbbbbBBbBbbbbBbBbbBBbB' },
    contents: 'Hello, Bob!',
  },
}

/** An EIP-2612 permit a site asks to sign: 5,000 USDC for the payee, more than the team Safe holds. */
const PERMIT = {
  types: {
    EIP712Domain: [
      { name: 'name', type: 'string' },
      { name: 'version', type: 'string' },
      { name: 'chainId', type: 'uint256' },
      { name: 'verifyingContract', type: 'address' },
    ],
    Permit: [
      { name: 'owner', type: 'address' },
      { name: 'spender', type: 'address' },
      { name: 'value', type: 'uint256' },
      { name: 'nonce', type: 'uint256' },
      { name: 'deadline', type: 'uint256' },
    ],
  },
  primaryType: 'Permit',
  domain: { name: 'USDC', version: '2', chainId: CHAIN, verifyingContract: USDC },
  message: { owner: SAFE, spender: PAYEE, value: '5000000000', nonce: '0', deadline: '1893456000' },
}
/** A site's calls asked for together (EIP-5792): 0.001 ETH to Bob and 0.002 ETH to Carol. */
export const PAY_BOB_AND_CAROL = {
  version: '2.0.0',
  chainId: toHex(CHAIN),
  from: SAFE,
  atomicRequired: true,
  calls: [
    { to: BOB, value: toHex(parseEther('0.001')) },
    { to: CAROL, value: toHex(parseEther('0.002')) },
  ],
}

/** A site the phishing list (src/data/phishdestroy.txt) names. */
const LISTED = 'https://aave-claim.io'

/** Waits for `selector` in the page, then clicks it. */
async function click(selector: string) {
  ;(await shown(selector)).click()
}

/** The first element `selector` finds, once there is one. */
async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

/** The member's Safes listed, with the team Safe's two transfers waiting; Bob and Carol in the
 * address book. */
async function home(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  await waiting(w)
  await book(db)
}

/** Team Safes beside the sample's, for the switcher's list: no chain has them. */
const MORE_SAFES = ['0x2c9b40d1e5a7f3b8c6d9e0f1a2b3c4d5e67f1d3a', '0x8e4f1c2b3a5d6e7f8091a2b3c4d5e6f708192a3b', '0x51d3a9e7c4b2f0e8d6c4a2b0f9e7d5c3b1a9f7e5'] as const

/** The same, with five team Safes: the sample's chosen, the all-sign one named "Treasury", one
 * hidden, so the switcher lists three, "Show all" and a hidden one under it. */
async function manySafes(db: IDBDatabase, w: World, order: Address[] = [ALL_SIGN_SAFE, ...MORE_SAFES]) {
  await home(db, w)
  for (const s of order) await addSafe(db, CHAIN, s)
  await renameSafe(db, CHAIN, ALL_SIGN_SAFE, 'Treasury')
  await hideSafe(db, CHAIN, MORE_SAFES[2], true)
}

/** The account menu over a screen (Max, 17 Dec, Q239: the screen under it dimmed): the member's
 * Safes with "Treasury" beside the team Safe, and the team Safe's history; `menuOver` opens the
 * menu once the screen's first row (`row`) shows, so the screen under it is whole. */
async function menuSafes(db: IDBDatabase, w: World) {
  await home(db, w)
  await addSafe(db, CHAIN, ALL_SIGN_SAFE)
  await renameSafe(db, CHAIN, ALL_SIGN_SAFE, 'Treasury')
  history(w)
}
const menuOver = (row: string) => async () => {
  await shown(row)
  await click('[data-testid="safe-switch"]')
}

/** What the extension's background counted for the toolbar icon (lib/waiting-badge.ts; it runs in
 * the play page, chrome.ts), as after the panel read the relayer's queue of each of `safes`: its
 * nonce, signers and threshold on the chain and the rows listed, each counted before the app opens. Nothing
 * where there is no background (the tests' Node). */
async function counted(db: IDBDatabase, w: World, safes: Address[]) {
  if (!ext()?.runtime?.sendMessage) return
  const watch = await watchList(db)
  for (const safe of safes) {
    const s = w.chain.safe(safe)
    const rows = [...w.relayer.queue.rows.values()].filter((r) => r.safe.toLowerCase() === safe.toLowerCase())
    await ext().runtime.sendMessage({ type: WAITING_MESSAGE, db: db.name, watch, read: { chain: CHAIN, safe, nonce: s.nonce, owners: s.owners, threshold: s.threshold, rows } })
  }
}

/** Home with what waits on top, after the round actions: the team Safe's two transfers, and five
 * tokens (USDT and FROST beside the sample's three), or eleven. */
const waitingHome =
  (many = false) =>
  async (db: IDBDatabase, w: World) => {
    await home(db, w)
    await moreTokens(db, w, SAFE, many)
  }

/** Home scrolled down once eight of its tokens show, so they stand under the screen bar. */
async function scrolledDown() {
  for (let i = 0; i < 300 && document.querySelectorAll('[data-testid="token-row"]').length < 8; i++) await new Promise((r) => setTimeout(r, 50))
  scrollTo({ top: 360, behavior: 'instant' })
}

/** A screen scrolled down `top` px once `css` shows, so its body goes under the screen bar and the
 * bar's head. */
const scrolledAt = (css: string, top: number) => async () => {
  await shown(css)
  scrollTo({ top, behavior: 'instant' })
}

/** The count badge of what waits for your signature: the five team Safes of manySafes, the team
 * Safe's two transfers and Treasury's one waiting for you, as the background counted them; the
 * team Safe on screen, or your wallet (`wallet`). Treasury was added last, so it
 * is under "Show all". */
const badged =
  (wallet = false) =>
  async (db: IDBDatabase, w: World) => {
    await manySafes(db, w, [...MORE_SAFES, ALL_SIGN_SAFE])
    await treasuryWaiting(w)
    await counted(db, w, [SAFE, ALL_SIGN_SAFE])
    if (wallet) await chooseSafe(db, CHAIN, WALLET)
  }

/** Whether the stand-ins answer (holdReads): while `held`, none does until `go`, which lets what
 * was asked through; `wait` comes then. */
const READS = { held: false, go: () => {}, wait: Promise.resolve() }

/** While READS.held, nothing but this page's own files answers: every read the app makes waits
 * (design/components.css, 59: a first read, and a read again behind last-known values). */
function holdReads() {
  const fetch = globalThis.fetch
  globalThis.fetch = (input, init) => (READS.held && new URL(input instanceof Request ? input.url : String(input), location.href).origin !== location.origin ? READS.wait.then(() => fetch(input, init)) : fetch(input, init))
}

/** Holds every read from now on, until READS.go(). */
function hold() {
  READS.held = true
  READS.wait = new Promise((done) => {
    READS.go = () => {
      READS.held = false
      done()
    }
  })
}

/** `seed`'s state, then nothing answers from the app's first read on: its placeholders stay. */
const neverRead = (seed: (db: IDBDatabase, w: World) => Promise<void>) => async (db: IDBDatabase, w: World) => {
  await seed(db, w)
  holdReads()
  hold()
}

/** The badge's team Safe on Home (badged), priced as on mainnet; the stand-ins answer until
 * backHome holds them. */
async function pricedBadged(db: IDBDatabase, w: World) {
  await badged()(db, w)
  pricedAsMainnet()
  holdReads()
}

/** Home once read, then Activity, then back to Home with every read held: the last-known values at
 * once, the refresh line on the band while they are read again. With `change`, the team Safe's ETH
 * 0.3 up meanwhile and the reads let through 2 s on, so only the figures that changed are marked. */
const backHome = (change: boolean) => async (w: World) => {
  await shown('[data-testid="pending-count"]')
  await shown('[data-testid="token-value"]')
  location.hash = `#/safe/${CHAIN}/${SAFE}/activity`
  await shown('[data-testid="activity"]')
  hold()
  if (change) w.chain.setBalance(SAFE, parseEther('1.72'))
  // where Activity's back control goes
  location.hash = `#/safe/${CHAIN}/${SAFE}`
  if (!change) return
  await shown('[data-testid="refresh-line"]')
  await new Promise((r) => setTimeout(r, 2000))
  READS.go()
}

/** Home of `safe` once read (`read` shows last), then Activity, then back to Home with every request to the chains `off`
 * picks refused: what they last gave stays, marked as old. */
const backHomeDown = (safe: Address, read: string, off: (w: World) => World['chain'][]) => async (w: World) => {
  await shown('[data-testid="balance-change"]')
  await shown(`[data-testid="${read}"]`)
  location.hash = `#/safe/${CHAIN}/${safe}/activity`
  await shown('[data-testid="activity"]')
  for (const c of off(w)) c.intercept(() => Promise.reject(new Error('the stand-in is down')))
  location.hash = `#/safe/${CHAIN}/${safe}`
  await shown('[data-testid="balance-old"]')
}

/** The badge's team Safe on Home (badged), priced as on mainnet, holding `h`: its balance at the
 * poster, the long or the longer size (components.css, 30, "The steady line"). */
const figureHome = (h?: Parameters<typeof holds>[2], priced = true) => async (db: IDBDatabase, w: World) => {
  await badged()(db, w)
  if (priced) pricedAsMainnet()
  if (h) holds(w, SAFE, h)
}

/** Home once read, then Settings, then back to Home by Settings' back control ("/"): the Safe's
 * Home at once, its last-known values behind the refresh line, never "Opening…". */
async function backFromSettings() {
  await shown('[data-testid="token-value"]')
  location.hash = '#/settings'
  await shown('[data-testid="settings"]')
  await new Promise((r) => setTimeout(r, 500))
  shown('a.screen-bar__back[href="#/"]').then((a) => a.click(), () => (location.hash = '#/'))
}

/** The team Safe's Activity (history), ENS's reverse lookups on the sample chain held, so
 * dave.eth is still read. */
async function namesHeld(db: IDBDatabase, w: World) {
  await home(db, w)
  history(w)
  const reverse = toFunctionSelector('reverse(bytes,uint256)')
  w.chain.intercept((method, p) => (method === 'eth_call' && String(p[0]?.to).toLowerCase() === ENS_RESOLVER[CHAIN].toLowerCase() && String(p[0]?.data).startsWith(reverse) ? new Promise(() => {}) : undefined))
}

/** Nothing waits: the member's Safes listed, the team Safe's queue empty, as the background counted
 * it. */
async function nothingWaits(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  await book(db)
  await counted(db, w, [SAFE])
}

/** The team Safe's transfers waiting as home seeds them, the 0.25 ETH to Bob with a second vote: a
 * contract's signature by the third signer whose code the RPC endpoint doesn't give
 * (lib/confirmations.ts: not checked). */
async function unchecked(db: IDBDatabase, w: World) {
  await home(db, w)
  w.relayer.queue.get(WAITING_HASH)!.confirmations!.push({ owner: THIRD_OWNER, signature: contractSignature(THIRD_OWNER, new Uint8Array(65).fill(7)), signatureType: 'CONTRACT_SIGNATURE', submissionDate: new Date().toISOString() } as never)
  w.chain.fail('eth_getCode', 'the stand-in fails this read', (p) => String(p[0]).toLowerCase() === THIRD_OWNER.toLowerCase())
}

/** The same, the team Safe given a long name in the account menu, so the bar cuts it. */
async function namedSafe(db: IDBDatabase, w: World) {
  await home(db, w)
  await renameSafe(db, CHAIN, SAFE, 'Family savings Safe for the house')
}

/** A Safe check before any Safe has been added to the sample account. */
async function sampleSigner(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
}

/** The same, with the sample site connected to the team Safe. */
async function withSite(db: IDBDatabase, w: World) {
  await home(db, w)
  await site(db)
}

/** A site connected to the team Safe, renamed as in namedSafe. */
async function namedWithSite(db: IDBDatabase, w: World) {
  await namedSafe(db, w)
  await site(db)
}

/** The same, with the member's own Winterlock Wallet chosen: funded, not created yet. */
async function wallet(db: IDBDatabase, w: World) {
  await home(db, w)
  await safes(db, WALLET)
}

/** The member's own Winterlock Wallet alone in the list, chosen, not created yet. */
async function walletAlone(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
}

/** A site's transaction the wallet refuses for its fee (lib/flat-dapps.ts, lowEth; Q323): the
 * wallet holds 0.0025 ETH, a new wallet's first balance; the transaction sends 0.002 ETH; the
 * relayer's quote says the fee is at most 0.000713 ETH. */
export const LOW_ETH_SAMPLE = { balance: parseEther('0.0025'), value: parseEther('0.002'), fee: parseEther('0.000713') }

/** A site's request over the wallet's screen from its bar's row, as the wallet opens it there
 * (screens/flat-sites.tsx, useFlatSiteAsk; play/catalog.tsx): null where no state set one.
 * `connected`: the flat wallet's Connected sites (FlatConnectedSites), where a state set them. */
export const SITE_ASK: { ask: FlatAsk | null; connection?: FlatConnection; connected?: FlatConnection[] } = { ask: null }

/** The tester page's Swap as a site asks for it (specs tester-flow.md, 5): from the wallet, 0.01
 * ETH for USDC through Uniswap's SwapRouter02 on Sepolia (exactInputSingle, WETH to USDC at the
 * 0.05 % pool), at least 363.48 USDC back; the relayer's quote says the fee is at most 0.000713 ETH. */
const SWAP_IN = parseEther('0.01')
const SWAP_DATA = encodeFunctionData({
  abi: parseAbi(['function exactInputSingle((address tokenIn, address tokenOut, uint24 fee, address recipient, uint256 amountIn, uint256 amountOutMinimum, uint160 sqrtPriceLimitX96) params) payable returns (uint256 amountOut)']),
  functionName: 'exactInputSingle',
  args: [{ tokenIn: WETH, tokenOut: USDC, fee: 500, recipient: WALLET, amountIn: SWAP_IN, amountOutMinimum: 363_480_000n, sqrtPriceLimitX96: 0n }],
})
const FLAT_WALLET = { owner: OWNER, safe: WALLET, nonce: 0n, balance: parseEther('0.3'), registration: '0x' as const }
const SWAP_QUOTE: FlatQuote = { url: '', chain: CHAIN, safe: WALLET, registration: '0x', hash: '0x', receiver: PAYEE, safeTxGas: 200_000n, baseGas: parseEther('0.000713') - 200_000n, total: parseEther('0.000713') }
const SWAP_TX: SiteTx = (() => {
  const intent = { kind: 'call' as const, nonce: 0n, to: SWAP_ROUTER, value: SWAP_IN, data: SWAP_DATA }
  const tx = safeTx({ to: SWAP_ROUTER, value: SWAP_IN, data: SWAP_DATA, nonce: 0n })
  return { review: { wallet: FLAT_WALLET, intent, tx, tree: undefined, quote: SWAP_QUOTE, known: false, similar: [] } as unknown as SiteTx['review'], tx: withFlatRefund(tx, SWAP_QUOTE), ignored: ['gas'] }
})()

/** A sign-in message (EIP-4361) the sample site asks the wallet to sign. */
const SIGN_IN = `app.example.org wants you to sign in with your Ethereum account:\n${WALLET}\n\nSign in to App Example.\n\nURI: ${SITE}\nVersion: 1\nChain ID: ${CHAIN}\nNonce: 8f2c1a7d\nIssued At: 2026-12-18T09:00:00Z`

/** The wallet alone on Home, the sample site's request to it in the flat wallet (lib/flat-dapps.ts,
 * FlatAsk): to connect, the Swap's transaction, or a message; or, with `connected`, the site
 * connected and no request (the site bar's). */
const flatAsk = (want: 'connect' | 'tx' | 'message' | 'connected') => async (db: IDBDatabase, w: World) => {
  await walletAlone(db, w)
  const base = { id: 1, origin: SITE, chain: CHAIN, approve: async () => {}, reject: () => {} }
  if (want === 'connected') SITE_ASK.connection = { origin: SITE, chain: CHAIN, safe: WALLET, owner: OWNER, disconnect: () => {} }
  else if (want === 'tx') SITE_ASK.ask = { ...base, tx: SWAP_TX }
  else if (want === 'message') SITE_ASK.ask = { ...base, message: { method: 'personal_sign', hash: hashMessage(SIGN_IN), body: SIGN_IN, permit: false } }
  else SITE_ASK.ask = base
}

/** The same Swap once the wallet is created, so the sample chain runs it: what it pays and gets. */
export async function flatSwap(db: IDBDatabase, w: World) {
  await walletCreated(db, w)
  w.chain.safe(WALLET).nonce = 0
  holds(w, WALLET, { eth: parseEther('0.3') })
  await flatAsk('tx')(db, w)
}

/** The wallet alone, the flat wallet's Connected sites listing `origins`, each seeing the wallet. */
const flatSites = (origins: string[]) => async (db: IDBDatabase, w: World) => {
  await walletAlone(db, w)
  SITE_ASK.connected = origins.map((origin) => ({ origin, chain: CHAIN, safe: WALLET, owner: OWNER, disconnect: () => {} }))
}

/** Once Home shows the wallet's balance (its screen settled, so the bar keeps what a tap opens), a tap. */
const homeTap = (testid: string) => async () => {
  await shown('[data-testid="balance-figure"]')
  await click(`[data-testid="${testid}"]`)
}

/** Past the guard of a request that appeared by itself (screens/dapp-ask.tsx, AskGuard), a tap. */
export const guardedTap = (testid: string) => async () => {
  await shown('[data-testid="dapp-guard"][data-guard="off"]')
  await click(`[data-testid="${testid}"]`)
}

/** The wallet alone on Home, holding LOW_ETH_SAMPLE's ETH, the sample site's transaction refused
 * over it. */
async function lowEthAsk(db: IDBDatabase, w: World) {
  await walletAlone(db, w)
  holds(w, WALLET, { eth: LOW_ETH_SAMPLE.balance, usdc: 0n, weth: 0n })
  SITE_ASK.ask = {
    id: 1,
    origin: SITE,
    chain: CHAIN,
    refused: lowEth(LOW_ETH_SAMPLE.balance, LOW_ETH_SAMPLE.value, LOW_ETH_SAMPLE.fee).review,
    approve: async () => {},
    reject: () => {},
  }
}

/** Home priced as on mainnet (world.ts, pricedAsMainnet): the member's own Winterlock Wallet alone
 * in the list, chosen, not created yet; it holds what the sample data gives it (0.3 ETH, 120 USDC
 * and 0.05 WETH), or nothing (`empty`). */
const pricedWallet = (empty: boolean) => async (db: IDBDatabase, w: World) => {
  await walletAlone(db, w)
  pricedAsMainnet()
  if (empty) holds(w, WALLET, { eth: 0n, usdc: 0n, weth: 0n })
}

/** The same a week later: the wallet created and its first transfer sent, a week of Activity, and
 * 0.42 ETH, 320 USDC, 0.05 WETH and 1,500 FROST, a token without a price. */
async function pricedWeek(db: IDBDatabase, w: World) {
  await pricedWallet(false)(db, w)
  await walletCreated(db, w)
  await walletHistory(db, w)
  await book(db)
  holds(w, WALLET, { eth: parseEther('0.42'), usdc: 320_000000n, frost: parseEther('1500') })
}

/** The flat wallet's token page in place of the catalog's, where a state set it (play/catalog.tsx;
 * screens/wallet-shell.tsx, flatTokenPage): Send on for what the wallet pays, its own Activity. */
export const FLAT_TOKEN = { on: false }

/** The week's wallet (pricedWeek) as the tester build shows it: Sepolia as Ethereum (lib/tester.ts,
 * as flatNetwork shows it), priced as on mainnet, and the flat wallet's token page. */
async function flatTesterWeek(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: CHAIN, as: 1 })
  FLAT_TOKEN.on = true
}

/** The week's wallet as the test networks' build shows it: on Sepolia, no prices (world.ts,
 * standIns), 0.42 ETH, 320 USDC and 1,500 FROST; the flat wallet's token page. */
async function flatTestnetWeek(db: IDBDatabase, w: World) {
  await walletAlone(db, w)
  await walletCreated(db, w)
  holds(w, WALLET, { eth: parseEther('0.42'), usdc: 320_000000n, frost: parseEther('1500') })
  FLAT_TOKEN.on = true
}

/** The team Safe's Home (home) with the Safe down to 0.0025 ETH (Q329). */
async function teamLowEth(db: IDBDatabase, w: World) {
  await home(db, w)
  holds(w, SAFE, { eth: parseEther('0.0025') })
}

/** The week's wallet (pricedWeek) down to 0.0025 ETH, a new wallet's first balance (Q323). */
async function lowEthWeek(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  holds(w, WALLET, { eth: parseEther('0.0025') })
}

/** The same, with 250 USDT paid in from outside an hour ago (world.ts, usdtFromOutside): a token
 * this browser hasn't seen the wallet deal with, listed because the chain prices it. */
async function pricedUsdt(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  usdtFromOutside(w)
}

/** The week's wallet (pricedWeek) sent three tokens unasked that look like spam (world.ts,
 * spamTokens): FROST stays in Home's list, the three go under "Other tokens" (#171). */
async function pricedSpam(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await spamTokens(db, w)
}

/** A build of mainnets stood in (#195; lib/chain.ts, NETWORKS_STAND_IN): the play page's chain read
 * as Ethereum and priced as it is (world.ts, pricedAsMainnet), Arbitrum One and Base each read
 * through a stand-in of its own (world.ts, standIns), wherever the app reads them (ctxFor): a token's
 * page there reads the account as on Ethereum, and Send's review acts there. */
function asMainnets(w: World) {
  pricedAsMainnet()
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: CHAIN, as: 1 }, { chain: 42161, as: 42161, ctx: async () => w.arb.chain.ctx() }, { chain: 8453, as: 8453, ctx: async () => w.base.chain.ctx() })
}

/** The week's wallet (pricedWeek) across a build of mainnets' three networks: 0.42 ETH, 320 USDC,
 * 0.05 WETH and 1,500 FROST on Ethereum, 0.25 ETH and 1,000 USDC on Arbitrum One, 0.12 ETH and 0.8
 * WETH on Base; created on each, as on Ethereum, so Send's review acts there (world.ts, standsOn). */
async function networksWallet(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  asMainnets(w)
  standsOn(w, 'base', WALLET)
  standsOn(w, 'arb', WALLET)
  holdsOn(w, 'base', WALLET, { eth: parseEther('0.12'), weth: parseEther('0.8') })
  holdsOn(w, 'arb', WALLET, { eth: parseEther('0.25'), usdc: 1_000_000000n })
}

/** Every token's balance held back for good, on each of the three networks; the Safe's own state,
 * its ETH with it, still answers on Home's. */
function tokensHang(w: World) {
  const never = () => new Promise<undefined>(() => {})
  w.base.chain.intercept(never)
  w.arb.chain.intercept(never)
  w.chain.intercept((m, p) => (m === 'eth_call' && String(p[0]?.to).toLowerCase() === MULTICALL3.toLowerCase() && String(p[0]?.data).includes('70a08231') ? never() : undefined))
}

/** The same token on two networks (Q62): the week's wallet holds USDC beside its ETH, 320 on
 * Ethereum and 1,000 on Arbitrum One, and nothing else. */
async function sameToken(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  asMainnets(w)
  holds(w, WALLET, { weth: 0n, frost: 0n })
  holdsOn(w, 'arb', WALLET, { usdc: 1_000_000000n })
}

/** The team Safe's Home across a build of mainnets (Q63): on Ethereum the sample's, 2 of 3; on
 * Arbitrum One a Safe at the same address with other signers, 1 of 2 (you and the proposer),
 * holding 0.2 ETH and 500 USDC; none on Base. */
async function networksDiffer(db: IDBDatabase, w: World) {
  await home(db, w)
  asMainnets(w)
  w.arb.chain.addSafe({ address: SAFE, owners: [OWNER, PROPOSER.address], threshold: 1, balance: parseEther('0.2') })
  holdsOn(w, 'arb', SAFE, { usdc: 500_000000n })
}

/** The team Safe's Home across a build of mainnets (#200): the sample's on Ethereum and no Safe at
 * its address on Arbitrum One or Base, where 250 USDC were sent to it on Arbitrum One. */
async function networksHeldApart(db: IDBDatabase, w: World) {
  await home(db, w)
  asMainnets(w)
  holdsOn(w, 'arb', SAFE, { usdc: 250_000000n })
}

/** networksDiffer, where Home read the team Safe last (lib/account-networks.ts, keepSafeNetworks):
 * standing on Ethereum and Arbitrum One, not on Base; so Receive names the two. */
async function networksDifferKept(db: IDBDatabase, w: World) {
  await networksDiffer(db, w)
  const t = w.chain.safe(SAFE)
  await keepSafeNetworks(db, SAFE, [CHAIN, 42161, 8453], [{ chain: CHAIN, threshold: t.threshold, owners: t.owners }, { chain: 42161, threshold: 1, owners: [OWNER, PROPOSER.address] }])
}

/** The account menu across a build of mainnets (Q63): the switcher's five team Safes (manySafes);
 * Treasury read standing on Ethereum and on Arbitrum One, with the same signers, as Home keeps it
 * (lib/account-networks.ts, keepSafeNetworks); the others on Ethereum alone. */
async function networksMenu(db: IDBDatabase, w: World) {
  await manySafes(db, w)
  asMainnets(w)
  const t = w.chain.safe(ALL_SIGN_SAFE)
  await keepSafeNetworks(db, ALL_SIGN_SAFE, [CHAIN, 42161, 8453], [CHAIN, 42161].map((chain) => ({ chain, threshold: t.threshold, owners: t.owners })))
}

/** pricedUsdt, the USDT hidden from Home on its page (lib/hidden-tokens.ts, #171). */
async function usdtHidden(db: IDBDatabase, w: World) {
  await pricedUsdt(db, w)
  await hideToken(db, CHAIN, WALLET, USDT)
}

/** Home in ETH, as on a test network (no prices): the Winterlock Wallet created, holding 1 wei and
 * nothing else, so the poster reads "< 0.00001 ETH" (#199). */
async function ethDust(db: IDBDatabase, w: World) {
  await walletAlone(db, w)
  await walletCreated(db, w)
  holds(w, WALLET, { eth: 1n, usdc: 0n, weth: 0n })
}

/** The team Safe (home) holding 0.000000000001 ETH, its ETH page's poster "< 0.00001 ETH" (#199). */
async function safeDust(db: IDBDatabase, w: World) {
  await home(db, w)
  holds(w, SAFE, { eth: 10n ** 6n })
}

/** The week's wallet (pricedWeek) with 1,234,567,890 SHIB in from outside (world.ts, shibIn). */
async function pricedShib(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await shibIn(db, w)
}

/** The week's wallet with long amounts in Activity (world.ts, longAmounts). */
async function pricedLong(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await longAmounts(db, w)
}

/** Activity: the team Safe (`team`), its History, with the two transfers that wait for your
 * signature and a site's call you signed, 1 of 2, in its queue (Home's block and the waiting screen
 * show them, Activity doesn't; Q148); or the Winterlock
 * Wallet's day and week, History alone (pricedLong): two swaps, ETH for USDC and USDC for WETH, a
 * call that moved nothing, one that failed, 1,234.56 USDC and 1,234,567,890 SHIB in. Priced as on
 * mainnet, so ETH, USDC and WETH show their logos. */
const activityList = (team: boolean) => async (db: IDBDatabase, w: World) => {
  if (team) {
    await home(db, w)
    pricedAsMainnet()
    history(w)
    waitingSigned(w)
  } else {
    await pricedLong(db, w)
    walletSwap(w)
    walletCalls(w)
  }
}

/** What waits on the team Safe (Q126, Q148), as Activity's states have it (activityList): the two
 * transfers that wait for your signature, the site's call you signed that waits on the other
 * signers, and its History; or, with nothing waiting (`none`), its History alone. */
const teamWaits =
  (none = false) =>
  async (db: IDBDatabase, w: World) => {
    if (none) {
      await nothingWaits(db, w)
      pricedAsMainnet()
      history(w)
    } else await activityList(true)(db, w)
  }

/** Nothing waits for your signature (Q135): on the team Safe, only the site's call you signed waits
 * on the other signers, 1 of 2, the two transfers not proposed. */
async function othersWait(db: IDBDatabase, w: World) {
  await nothingWaits(db, w)
  pricedAsMainnet()
  history(w)
  waitingSigned(w)
}

/** What waits on the team Safe across a build of mainnets (#195): on Ethereum as teamWaits() has
 * it, 2 to sign and 1 waiting; on Arbitrum One a Safe at its address with the same signers, 2 of 3,
 * and three payments to Carol, 0.1, 0.2 and 0.3 ETH, listed at Safe's service there, each with the
 * proposer's signature, one of the two it needs. The team Safe is joined there too, so the
 * background watches it there and counts them, as after the panel read that queue (as counted() has
 * it on the play page's chain); Home reads no queue but its own network's. */
async function waitsOnTwo(db: IDBDatabase, w: World) {
  await teamWaits()(db, w)
  asMainnets(w)
  const t = w.chain.safe(SAFE)
  w.arb.chain.addSafe({ address: SAFE, owners: t.owners, threshold: t.threshold, balance: parseEther('0.2') })
  await keepSafeNetworks(db, SAFE, [CHAIN, 42161, 8453], [CHAIN, 42161].map((chain) => ({ chain, threshold: t.threshold, owners: t.owners })))
  const rows = await Promise.all(
    ['0.1', '0.2', '0.3'].map(async (eth, i) => {
      const tx = safeTx({ to: CAROL, value: parseEther(eth), nonce: BigInt(i) })
      const hash = safeTxHashOf(42161, SAFE, tx)
      const confirmations = [{ owner: PROPOSER.address, signature: await PROPOSER.sign({ hash }), signatureType: 'EOA', submissionDate: new Date().toISOString() }]
      return listing(SAFE, tx, hash, { proposer: PROPOSER.address, confirmationsRequired: t.threshold, confirmations })
    }),
  )
  w.arb.service.put(...rows)
  await putSetting(db, 'joinedSafes', [...((await setting<JoinedSafe[]>(db, 'joinedSafes')) ?? []), { chain: 42161, safe: SAFE, at: Date.now() }])
  if (!ext()?.runtime?.sendMessage) return
  await ext().runtime.sendMessage({ type: WAITING_MESSAGE, db: db.name, watch: await watchList(db), read: { chain: 42161, safe: SAFE, nonce: 0, owners: t.owners, threshold: t.threshold, rows } })
}

/** The team Safe's Activity across a build of mainnets (Q130): standing on Ethereum and Arbitrum
 * One (networksDifferKept), its History on Ethereum (history) and 500 USDC from Carol on Arbitrum One
 * two hours ago, one list over two networks. */
async function teamOnTwo(db: IDBDatabase, w: World) {
  await networksDifferKept(db, w)
  history(w)
  const usdc = L2_TOKENS[42161].usdc
  w.arb.service.token(usdc, 'USDC', 6)
  w.arb.service.receive(SAFE, { from: CAROL, value: parseUnits('500', 6), token: usdc, hash: keccak256(toBytes('winterlock play: 500 USDC from Carol on Arbitrum One')), at: new Date(Date.now() - 2 * 3_600_000).toISOString() })
}

/** Activity across a build of mainnets' three networks (#195): the week's wallet (networksWallet),
 * its week on Ethereum (walletHistory) and what came in on Arbitrum One and Base (world.ts,
 * networksHistory); `down`: Base's Safe's Transaction Service doesn't answer. */
const acrossNetworks =
  (down = false) =>
  async (db: IDBDatabase, w: World) => {
    await networksWallet(db, w)
    networksHistory(w)
    if (down) w.base.service.down = true
  }

/** Every request to the service at `url` unanswered, until the app's own limit ends it. */
function serviceHangs(url: string) {
  const fetch = globalThis.fetch
  globalThis.fetch = (input, init) => {
    if (!String(input).startsWith(url)) return fetch(input, init)
    return new Promise((_, no) => init?.signal?.addEventListener('abort', () => no(init.signal!.reason)))
  }
}

/** Activity's filter, once History shows: its chip opened, and each of `keys`' choices made in turn
 * (screens/activity.tsx, filterChoices: a network's chain id, a token's "chain:contract"); none, the
 * menu left open. */
const filterBy =
  (...keys: string[]) =>
  async () => {
    await shown('[data-testid="activity-day"]')
    await click('[data-testid="activity-filter-button"]')
    for (const [i, key] of keys.entries()) {
      if (i) await click('[data-testid="activity-filter-button"]')
      await click(`[data-testid="activity-filter-choice"][data-key="${key}"]`)
    }
  }

/** Activity's filter set to each of `keys` in turn (filterBy), then its menu opened again: "Clear the
 * filter" first in it. */
const filterThenOpen =
  (...keys: string[]) =>
  async () => {
    await filterBy(...keys)()
    await click('[data-testid="activity-filter-button"]')
  }

/** Settings' Notifications (#172), scrolled into view. */
const notifications = async () => (await shown('[data-testid="waiting-panel"]')).scrollIntoView({ block: 'center' })

/** A site whose host takes more than two lines in the site bar at 320 and 360 px: the bar cuts its
 * first labels, never its registrable domain, claim-rewards.example. */
export const LONG_SITE = 'https://connect.wallet.app.example.org.claim-rewards.example'

/** The networks a build of mainnets offers, which the site bar's states may stand in for this
 * build's Sepolia (lib/site-chains.ts, STAND_IN_NETWORKS). */
export const MAINNETS = [1, 42161, 8453]

/** The site bar's states (#181): the week's wallet (pricedWeek) on Home, the team Safe named
 * "Treasury" beside it, and `origin` open in this window's active tab (chrome.ts, activeTabAt):
 * Uniswap where none is named, its favicon the one Uniswap serves, as Chrome's favicon cache would
 * give it; another site's a data: URL, as Firefox gives one. The site connected to the wallet, to
 * Treasury (`to`), or not at all (null); the networks of a build of mainnets offered in Connect
 * where `mainnets`, or `networks` in place of the build's. */
const siteBar =
  (o: { to?: 'wallet' | 'treasury' | null; origin?: string; mainnets?: boolean; networks?: number[] } = {}) =>
  async (db: IDBDatabase, w: World) => {
    const origin = o.origin ?? UNISWAP
    const to = o.to === undefined ? 'wallet' : o.to
    await pricedWeek(db, w)
    await addSafe(db, CHAIN, SAFE)
    await renameSafe(db, CHAIN, SAFE, 'Treasury')
    if (to) await site(db, origin, to === 'treasury' ? SAFE : WALLET)
    STAND_IN_NETWORKS.splice(0, STAND_IN_NETWORKS.length, ...(o.networks ?? (o.mainnets ? MAINNETS : [])))
    activeTabAt(origin)
  }

/** Arbitrum Sepolia, a network the team Safe Treasury isn't on, beside Sepolia, where a site's own
 * request asks for it (siteAskOther). */
export const ASKED_NETWORK = 421614

/** A site's own request to connect (#261), in the site bar's steps, once Home shows: `origin` asks
 * (eth_requestAccounts) from the stand-in's tab, then each tap in order once the request's buttons
 * are live (screens/dapp-ask.tsx, AskGuard). */
const siteAsk =
  (origin: string, ...testids: string[]) =>
  async () => {
    await ask(origin, 'eth_requestAccounts')()
    await shown('[data-testid="dapp-guard"][data-guard="off"]')
    for (const id of testids) await click(`[data-testid="${id}"]`)
  }

/** Uniswap's own request to connect on Arbitrum Sepolia (ASKED_NETWORK), as a connected site's
 * wallet_switchEthereumChain asks where the build serves it: Treasury, on Sepolia alone, picked,
 * then Next, so the network step says what the site asked for. */
async function siteAskOther() {
  await shown('[data-testid="safe"]')
  enqueue({ origin: UNISWAP, tabId: null }, null, { kind: 'connect', chain: ASKED_NETWORK }).then(
    (a) => console.info('play: Uniswap got', a),
    (e) => console.info('play: Uniswap was told', e),
  )
  const choice = `[data-testid="site-bar-choice"][data-value="${SAFE}"]`
  await shown('[data-testid="dapp-guard"][data-guard="off"]')
  await click(choice)
  await shown(`${choice}[data-picked="yes"]`)
  await click('[data-testid="site-bar-next"]')
}

/** The site bar's taps, in order: each waits for its control. */
const barTaps =
  (...testids: string[]) =>
  async () => {
    for (const id of testids) await click(`[data-testid="${id}"]`)
  }

/** Connect from the site bar with the team Safe Treasury, on one network: picked, then Next. */
async function barTreasury() {
  const choice = `[data-testid="site-bar-choice"][data-value="${SAFE}"]`
  await click('[data-testid="site-bar-connect"]')
  await click(choice)
  await shown(`${choice}[data-picked="yes"]`)
  await click('[data-testid="site-bar-next"]')
}

/** A site asks once the home shows (the panel listens for sites by then); its answer is logged. */
const ask = (origin: string, method: string, params: unknown[] = []) => async () => {
  await shown('[data-testid="safe"]')
  siteAsks(origin, method, params).then(
    (a) => console.info(`play: ${origin} got`, a),
    (e) => console.error('play:', e),
  )
}

/** The relayer that sent the sample transactions whose details the play page shows: an address of
 * its own. */
const RELAY_SENDER = getAddress(`0x${keccak256(toBytes('winterlock play: the relayer')).slice(26)}`)

/** A sample transaction's hash on the chain, as world.ts makes it from its label. */
const chainHash = (label: string) => keccak256(toBytes(`winterlock play: ${label}`))

/** `safe`'s executed transaction at `nonce` (`label` in world.ts) as its details read it
 * (lib/activity.ts, readFee): with `refund`, it paid back the relayer that sent it, in ETH or
 * `token`; with `signed`, the service lists those signers' confirmations; and the chain gives its
 * receipt, 98,421 gas at 1.5 gwei from `sender` (the relayer where none is given), with the Safe's
 * ExecutionSuccess or ExecutionFailure and what it paid back. */
function receiptOf(w: World, safe: Address, nonce: number, label: string, o: { refund?: { value: bigint; token?: Address }; signed?: Address[]; sender?: Address }) {
  const row = w.service.atNonce(safe, nonce).find((r) => r.isExecuted)!
  if (o.refund) Object.assign(row, { gasPrice: '1', gasToken: o.refund.token ?? zeroAddress, refundReceiver: RELAY_SENDER })
  if (o.signed) row.confirmations = o.signed.map((owner) => ({ owner, signature: null, signatureType: 'EOA', submissionDate: new Date().toISOString() }))
  const safeTxHash = keccak256(safeTxData(CHAIN, safe, fromService(row)))
  const hash = chainHash(label)
  const event = row.isSuccessful === false ? 'ExecutionFailure(bytes32,uint256)' : 'ExecutionSuccess(bytes32,uint256)'
  const receipt = {
    transactionHash: hash,
    blockNumber: '0x1',
    from: o.sender ?? RELAY_SENDER,
    to: safe,
    status: '0x1',
    gasUsed: toHex(98_421),
    effectiveGasPrice: toHex(1_500_000_000),
    logs: [{ address: safe, topics: [toEventSelector(event), safeTxHash], data: padHex(toHex(o.refund?.value ?? 0n), { size: 32 }) }],
  }
  w.chain.intercept((method, params) => (method === 'eth_getTransactionReceipt' && String(params[0]).toLowerCase() === hash.toLowerCase() ? receipt : undefined))
}

/** The details opened as a person opens them, from the row in Activity of the transaction `label`
 * names (world.ts); with `fold`, a team Safe's Details opened too. */
const openRow =
  (label: string, fold = false) =>
  async () => {
    await click(`[data-testid="activity-row"][data-hash="${chainHash(label)}"]`)
    if (fold) await click('[data-testid="activity-detail-more"] > summary')
  }

/** The five transactions the details are shown with: the team Safe's 0.5 ETH from Carol (a transfer
 * in: the sender paid, nothing read) and 200 USDC to Bob (your address book), sent by the relayer
 * and paid back 0.00042 ETH, signed by you and the proposer; your Winterlock Wallet's 41.86 USDC
 * swapped for WETH, paid back 1.24 USDC, and its call to the site that failed, paid back 0.00031 ETH;
 * your signer added to the team Safe, signed by the proposer and the third signer, sent by the
 * proposer, who paid the fee. */
const DETAILS: { kind: string; label: string; what: string; seed: (db: IDBDatabase, w: World) => Promise<void>; fold?: boolean }[] = [
  { kind: 'received', label: '0.5 ETH from Carol', what: 'the team Safe’s 0.5 ETH from Carol: a transfer in, so the sender paid the fee and nothing is read', seed: activityList(true) },
  {
    kind: 'sent',
    label: '200 USDC to Bob',
    what: 'the team Safe’s 200 USDC to Bob, a name from your address book; the relayer sent it and the Safe paid it back 0.00042 ETH; its Details fold closed',
    seed: async (db, w) => {
      await activityList(true)(db, w)
      receiptOf(w, SAFE, 1, '200 USDC to Bob', { refund: { value: parseEther('0.00042') }, signed: [OWNER, PROPOSER.address] })
    },
  },
  {
    kind: 'swap',
    label: '41.86 USDC swapped for WETH',
    what: 'your Winterlock Wallet’s 41.86 USDC swapped for 0.0278 WETH at the site’s contract, the relayer paid back 1.24 USDC; no Details fold on your own wallet',
    seed: async (db, w) => {
      await activityList(false)(db, w)
      receiptOf(w, WALLET, 2, '41.86 USDC swapped for WETH', { refund: { value: parseUnits('1.24', 6), token: USDC } })
    },
  },
  {
    kind: 'failed',
    label: 'a call to the site that failed',
    what: 'your Winterlock Wallet’s call to the site with 0.01 ETH that failed: Failed in red with why, nothing moved, the relayer still paid back 0.00031 ETH',
    seed: async (db, w) => {
      await activityList(false)(db, w)
      receiptOf(w, WALLET, 4, 'a call to the site that failed', { refund: { value: parseEther('0.00031') } })
    },
  },
  {
    kind: 'signer',
    label: 'your signer added',
    what: 'your signer added to the team Safe, threshold 2; its Details fold open: nonce 0, the SafeTx hash, 2 of 2 signed by the proposer and the third signer, sent by the proposer, who paid the fee',
    seed: async (db, w) => {
      await activityList(true)(db, w)
      receiptOf(w, SAFE, 0, 'your signer added', { signed: [PROPOSER.address, THIRD_OWNER], sender: PROPOSER.address })
    },
    fold: true,
  },
]

// --- the address book from a transaction's details (Max, 17 Dec, Q172) ---

/** The team Safe's Activity (activityList), whose details offer a party for the address book. */
const bookSeed = activityList(true)

/** The details of `label` (world.ts) opened from its row in Activity, once its party's ENS name
 * shows where `ens`; with `naming`, the offer tapped, the naming step open with the name it offers;
 * with `saved`, the name `saved` typed and saved. */
const bookAt = (label: string, o: { ens?: boolean; naming?: boolean; saved?: string } = {}) => async () => {
  await openRow(label)()
  if (o.ens) await shown('[data-testid="activity-detail-name"][data-from="ens"]')
  if (!o.naming && !o.saved) return void (await shown('[data-testid="activity-detail-book"]'))
  await click('[data-testid="activity-detail-book"]')
  await shown('[data-testid="to-book-name"]')
  if (!o.saved) return
  await type('[data-testid="to-book-name"]', o.saved)
  await click('[data-testid="to-book-save"]:not([disabled])')
  await shown('[data-testid="activity-detail-name"][data-from="book"]')
}

const DAVE_IN = '1,500 FROST from Dave'
const SITE_CALL = 'a site’s call'

/** The offer at rest and naming (A, Q193): 1,500 FROST from dave.eth, a name ENS gives and nothing else. */
const BOOK_STATES: State[] = [
  { id: 'activity-detail-book', label: 'A transaction’s details, 1,500 FROST from dave.eth, a name only ENS gives: “Add to address book” under the address, the book’s icon before the words, as under Send’s “To” (A, Q193)', route: `/safe/${CHAIN}/${SAFE}/activity`, seed: bookSeed, then: bookAt(DAVE_IN, { ens: true }) },
  { id: 'activity-detail-book-naming', label: 'The same, “Add to address book” tapped: Send’s naming step over the address, “dave.eth” offered in the name field, Save and the cross that cancels it (Escape too), adding nothing', route: `/safe/${CHAIN}/${SAFE}/activity`, seed: bookSeed, then: bookAt(DAVE_IN, { ens: true, naming: true }) },
]

/** Send's address book open over "To" (send-book), a contract among its entries: the site's
 * contract, saved from a transaction's details as "Swap site". */
async function weekWithContract(db: IDBDatabase, w: World) {
  await weekWithTreasury(db, w)
  await putBookEntry(db, SITE_CONTRACT, 'Swap site', true)
}

// --- Send, through the catalog's port (play/catalog-send.tsx) ---

/** Types `value` into the field `selector` finds, as a person does. */
async function type(selector: string, value: string) {
  const el = (await shown(selector)) as HTMLInputElement
  el.value = value
  el.dispatchEvent(new Event('input', { bubbles: true }))
}

/** An address that looks like Bob's: his first six and last six hex digits, zeros between. */
export const LOOKS_LIKE_BOB = getAddress(`0x${BOB.slice(2, 8)}${'0'.repeat(28)}${BOB.slice(-6)}`)

/** The week's wallet (pricedWeek) with the team Safe joined beside it, named "Treasury": an account
 * of the person's own for Send's address book. */
async function weekWithTreasury(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await addSafe(db, CHAIN, SAFE)
  await renameSafe(db, CHAIN, SAFE, 'Treasury')
}

/** `amount` in Send's amount field, once the form has read the balance (the slider follows it). */
const amountOf = (amount: string) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="amount-input"]', amount)
}

/** Send's form once it has read the balance: Dave's address in "To", which neither the person's
 * accounts nor the address book know; "Add to address book" tapped and "Dave" typed as its name,
 * and, where `saved`, that saved. */
const toDave = (saved: boolean) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', DAVE)
  await click('[data-testid="to-book-hint"]')
  await type('[data-testid="to-book-name"]', 'Dave')
  if (saved) await click('[data-testid="to-book-save"]:not([disabled])')
}

/** Send's form on the week's wallet, the play page's chain standing in for `as` (lib/chain.ts,
 * NETWORKS_STAND_IN), as a build of mainnets sends there, so the form names that network and names
 * are looked up for it; the ENS gateways for offchain names switched off where `gateways` is false. */
const nameSeed =
  (as: number, gateways = true) =>
  async (db: IDBDatabase, w: World) => {
    await pricedWeek(db, w)
    NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: CHAIN, as })
    if (!gateways) await setServiceOn(db, ENS_GATEWAYS_ID, false)
  }

/** Your wallet on Ethereum, a payment of 0.01 ETH to Bob sent when gas is low, waiting at nonce 0
 * (play/catalog-send.tsx, LOW_GAS_KEY). */
const lowGasWaiting = async (db: IDBDatabase, w: World) => {
  await nameSeed(1)(db, w)
  await putSetting(db, LOW_GAS_KEY, { chain: CHAIN, safe: WALLET, to: BOB, value: String(parseEther('0.01')), decimals: 18, unit: 'ETH', nonce: 0 })
}

/** `typed` in Send's "To" once the form has read the balance, then the lookup's answer under it. */
const toName = (typed: string) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', typed)
  await shown('[data-testid="to-name-source"], [data-testid="to-name-state"][data-state="failed"]')
}

/** Send's form once it has read the balance, the team Safe's address in "To": a Safe on Ethereum
 * alone, so on another network its warning stands under the address (#201). */
const toTeamSafe = async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', SAFE)
  await shown('[data-testid="to-elsewhere"]')
}

/** Send's form once it has read the balance: 0.01 ETH to `to`, then Review, and the review shown,
 * its Details fold open where `details`. */
const reviewTo = (to: Address, details = false) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="amount-input"]', '0.01')
  await type('[data-testid="to-input"]', to)
  await shown('[data-testid="to-address"]')
  await click('[data-testid="review"]')
  const fold = (await shown('[data-testid="tx-details"]')) as HTMLDetailsElement
  if (details) fold.open = true
}

/** Send's form with `amount` ETH to Bob and Review pressed, until the review's refusal shows. */
const refusedTo = (amount: string) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="amount-input"]', amount)
  await type('[data-testid="to-input"]', BOB)
  await shown('[data-testid="to-address"]')
  await click('[data-testid="review"]')
  await shown('[data-testid="error"]')
}

/** Send's review of 0.01 ETH to Bob, its fee options opened (screens/send.tsx, FeeOptions), then
 * each tap in turn, and what it shows next waited for. */
const feesOpen =
  (...taps: [tap: string, then: string][]) =>
  async () => {
    await reviewTo(BOB)()
    ;((await shown('[data-testid="fee-options"]')) as HTMLDetailsElement).open = true
    for (const [tap, then] of taps) {
      await click(`[data-testid="${tap}"]`)
      await shown(then)
    }
  }

/** Send's review of 0.01 ETH to Bob on Ethereum as it opens: its fee options loaded, both folds
 * closed and "Send when gas is low" unchecked. */
const reviewOnEthereum = async () => {
  await reviewTo(BOB)()
  await shown('[data-testid="fee-options"]')
  await shown('[data-testid="fee-low-gas"]')
}

/** The same, "Send when gas is low" checked: its sentence under it, the fee's figures marked. */
const lowGasChecked = async () => {
  await reviewOnEthereum()
  await click('[data-testid="fee-low-gas"]')
  await shown('[data-testid="fee-low-gas-body"]')
}

/** Send's review as send-review seeds it and the play page's stand-in run `standIn` (play/catalog-
 * send.tsx, send:standIn). */
export const paidSeed = (standIn?: StandIn) => async (db: IDBDatabase, w: World) => {
  await pricedWeek(db, w)
  if (standIn) await putSetting(db, STAND_IN_KEY, standIn)
}

/** Send's review of 0.01 ETH to Bob, its hold pressed and held to the end, then `until` shown: the
 * stand-in run after the signature. */
export const heldUntil = (until: string) => async () => {
  await reviewTo(BOB)()
  ;(await shown('[data-testid="hold-send"]:not([disabled])')).dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))
  await shown(until)
}

/** heldUntil Paid, then the stand-in payment at Safe's service stand-in, executed now under the
 * hashes the screen shows (its Transaction details' route and its transaction hash), so its details
 * open as a row of Activity opens them, and Activity lists it. */
export const heldToPaid = async (w: World) => {
  await heldUntil('[data-testid="done"][data-status="paid"]')()
  const route = (await shown('[data-testid="result-details"]')).getAttribute('href')!
  const id = decodeURIComponent(route.split('/activity/tx/')[1].split('/')[0]) as Hex
  const hash = (await shown('[data-testid="result-hash"]')).dataset.value as Hex
  w.service.put(listing(WALLET, safeTx({ to: BOB, value: parseEther('0.01'), nonce: 1n }), id, { isExecuted: true, isSuccessful: true, transactionHash: hash, executionDate: new Date().toISOString(), confirmationsRequired: 1 }))
}

/** A transfer the proposer proposed from the team Safe, as the wallet proposes one: 0.01 ETH to Bob,
 * the relayer's refund at most 0.00022 ETH, at the nonce after the two that wait (5); 1 of its 2
 * signatures. */
const COSIGN = safeTx({ to: BOB, value: parseEther('0.01'), nonce: 5n, baseGas: 220_000n, gasPrice: 1_000_000_000n, refundReceiver: RELAY_SENDER })
const COSIGN_HASH = safeTxHashOf(CHAIN, SAFE, COSIGN)

/** home, COSIGN in the relayer's queue with the proposer's signature, and the stand-in Sign and Send
 * on its review (play/catalog-send.tsx, team:standIn), its run after the hold ending as `standIn`
 * says (send:standIn). */
const cosignSeed = (standIn?: StandIn) => async (db: IDBDatabase, w: World) => {
  await home(db, w)
  const a = await w.relayer.queue.propose(SAFE, { ...toService(COSIGN), contractTransactionHash: COSIGN_HASH, sender: PROPOSER.address, signature: await PROPOSER.sign({ hash: COSIGN_HASH }) })
  if (a.status >= 300) throw new Error(`the relayer’s stand-in refused the proposal: ${JSON.stringify(a.body)}`)
  await putSetting(db, TEAM_STAND_IN_KEY, true)
  if (standIn) await putSetting(db, STAND_IN_KEY, standIn)
}

/** COSIGN's review, its hold pressed and held to the end, then `until` shown. */
const cosignHeldUntil = (until: string) => async () => {
  ;(await shown('[data-testid="hold-send"]:not([disabled])')).dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))
  await shown(until)
}

/** cosignHeldUntil Paid, then COSIGN at Safe's service stand-in, executed now under the transaction
 * hash the screen shows, so its Transaction details open as a row of Activity opens them. */
const cosignToPaid = async (w: World) => {
  await cosignHeldUntil('[data-testid="done"][data-status="paid"]')()
  const hash = (await shown('[data-testid="result-hash"]')).dataset.value as Hex
  const confirmations = [{ owner: PROPOSER.address, signature: await PROPOSER.sign({ hash: COSIGN_HASH }), signatureType: 'EOA', submissionDate: new Date().toISOString() }]
  w.service.put(listing(SAFE, COSIGN, COSIGN_HASH, { isExecuted: true, isSuccessful: true, transactionHash: hash, executionDate: new Date().toISOString(), proposer: PROPOSER.address, confirmations }))
}

/** The team Safe adding a signer with a call to itself, at its nonce 5 after the two transfers that
 * wait: addOwnerWithThreshold(teammate, 2), proposed at the relayer with the proposer's signature. */
const ADD_OWNER = safeTx({
  to: SAFE,
  value: 0n,
  data: encodeFunctionData({ abi: parseAbi(['function addOwnerWithThreshold(address owner, uint256 _threshold)']), functionName: 'addOwnerWithThreshold', args: [TEAMMATE, 2n] }),
  nonce: 5n,
})
export const ADD_OWNER_HASH = safeTxHashOf(CHAIN, SAFE, ADD_OWNER)

/** home, ADD_OWNER in the relayer's queue, and the stand-in Sign and Send on its review
 * (team:standIn), which refuses it as the wallet does (lib/team-send.ts, teamSelfCall). */
async function selfCall(db: IDBDatabase, w: World) {
  await home(db, w)
  const a = await w.relayer.queue.propose(SAFE, { ...toService(ADD_OWNER), contractTransactionHash: ADD_OWNER_HASH, sender: PROPOSER.address, signature: await PROPOSER.sign({ hash: ADD_OWNER_HASH }) })
  if (a.status >= 300) throw new Error(`the relayer’s stand-in refused the proposal: ${JSON.stringify(a.body)}`)
  await putSetting(db, TEAM_STAND_IN_KEY, true)
}

/** A state's own Sign and Send (play/catalog-send.tsx, TX_ACTS): where it stands, `standing`; the
 * vote, `sign` (nothing signed but where it says). */
const acts = (a: Partial<TxActions> & Pick<TxActions, 'standing'>): TxActions => ({
  sign: async () => {},
  send: async () => {},
  refusal: () => null,
  ...a,
})

/** home, the review of the 500 USDC to Carol at nonce 4 handed in: the relayer holds it until the
 * Safe's transaction at nonce 3, the 0.25 ETH to Bob, has gone. */
async function handedInBehind(db: IDBDatabase, w: World) {
  await home(db, w)
  TX_ACTS.act = acts({ standing: async () => ({ phase: 'sending', behind: 3n }) })
}

/** home, the review of the 0.25 ETH to Bob, its vote posted for real to the relayer's queue, whose
 * answer to the write never comes (the browser's "Failed to fetch"), its reads answered: the
 * queue's own words (lib/queues.ts, POST_TEXTS.lost). */
async function lostVote(db: IDBDatabase, w: World) {
  await home(db, w)
  w.relayer.queue.intercept = (method) => {
    if (method === 'POST') throw new TypeError('Failed to fetch')
    return undefined
  }
  TX_ACTS.act = acts({
    standing: async () => ({ phase: 'signatures', have: 1, of: 2 }),
    async sign(hash, step) {
      // an approved hash's signature: the owner in r, nothing in s, v 1, as the queue lists one
      const signature = `0x${OWNER.slice(2).toLowerCase().padStart(64, '0')}${'0'.repeat(64)}01` as const
      await postConfirmation(await queuesFor(db, CHAIN), SAFE, WAITING, hash, OWNER, signature, step)
    },
  })
}

/** COSIGN as a new review quotes it once ETH's price moved: the same call and nonce, a higher fee. */
const COSIGN_AGAIN = safeTx({ ...COSIGN, gasPrice: 1_150_000_000n })

/** COSIGN on its review, the hold's signature taken and the relayer refusing its fee, as ETH's price
 * moved; Review again reads COSIGN_AGAIN, whose hold only signs. Nothing is signed or sent. */
async function feeMoved(db: IDBDatabase, w: World) {
  await cosignSeed()(db, w)
  let signed = false
  const hash = safeTxHashOf(CHAIN, SAFE, COSIGN_AGAIN)
  TX_ACTS.act = acts({
    standing: async (_, h) => ({ phase: signed && h === COSIGN_HASH ? 'ready' : 'signatures', have: h === COSIGN_HASH && signed ? 2 : 1, of: 2 }),
    async sign() {
      signed = true
      throw new FeeMovedError()
    },
    renew: async () => ({ chain: CHAIN, safe: SAFE, owner: OWNER, tx: COSIGN_AGAIN, hash, threshold: 2 }) as TeamProposal,
    propose: async () => {},
  })
}

export const STATES: State[] = [
  { id: 'first-open', label: 'Welcome to the local Anvil wallet', route: '/' },
  ...WELCOME_STATES,
  { id: 'settings-first', label: 'Settings before opening a wallet', route: '/settings' },
  // setup's recovery words, 24 by default and 12 to choose (#279), down each column, and their check of three words (#274)
  { id: 'words-24', label: 'Recovery words: 24 sample words numbered down each column, 01–08, 09–16 and 17–24, under the lead and its warning, “Write them down in order. Never tell anyone, not even us.”, “Never tell anyone” underlined; “Use 12 words instead” under them, then “I wrote them down”; fits 320 × 600 and 360 × 600 px, a step larger at 360, nothing scrolls', route: '/words/24' },
  { id: 'words-12', label: 'Recovery words: 12 words down each column, 01–04, 05–08 and 09–12, the line over them, “12 words: shorter, not ready for stronger keys.”, then “Use 24 words instead”', route: '/words/12' },
  { id: 'words-check-24', label: 'Check your words, from 24: word #6, then #11 and #22, each among four of your own words; a wrong pick shows the words again', route: '/words/24/confirm' },
  { id: 'words-check-12', label: 'Check your words, from 12: three words too, word #3, then #11 and #12', route: '/words/12/confirm' },
  { id: 'home', label: 'Home: a team Safe, ETH, USDC and WETH, 2 to sign', route: '/', seed: home },
  { id: 'home-named', label: 'Home: the team Safe named “Family savings Safe for the house”, “Safe: ” and its name cut in the bar', route: '/', seed: namedSafe },
  { id: 'waiting', label: 'Waiting: the team Safe’s two transfers to sign, each in its own amber-tinted box with the dot (Q148)', route: `/safe/${CHAIN}/${SAFE}/waiting`, seed: home },
  { id: 'queue-unchecked', label: 'Pending transactions on the shared Safe, the 0.25 ETH to Bob with a signer’s contract signature the RPC endpoint couldn’t check: “The queue lists a signature for it that your RPC endpoint couldn’t check.”', route: `/safe/${CHAIN}/${SAFE}/waiting`, seed: unchecked },
  { id: 'sign', label: 'Review the team Safe’s transfer of 0.25 ETH to bob.eth', route: `/safe/${CHAIN}/${SAFE}/tx/${WAITING_HASH}`, seed: home },
  { id: 'wallet', label: 'Home: Winterlock Wallet, not created yet', route: '/', seed: wallet },
  { id: 'switcher', label: 'The account menu open: your wallet, the first three Safes, each always in its place, the one open now filled with a bar at its edge, Show all over two more, one hidden', route: '/', seed: manySafes, then: menuOver('[data-testid="token-row"]') },
  { id: 'menu-open', label: 'The account menu open on the team Safe’s Activity: it hangs from the account’s row over the back control and “Activity”, and everything under the row is dimmed, the head and the history (Q239); a tap on the dimmed screen closes the menu and reaches nothing under it', route: `/safe/${CHAIN}/${SAFE}/activity`, seed: menuSafes, then: menuOver('[data-testid="activity-row"]') },
  { id: 'menu-open-home', label: 'The account menu open on the team Safe’s Home, everything under the account’s row dimmed (Q239)', route: '/', seed: menuSafes, then: menuOver('[data-testid="token-row"]') },
  { id: 'waiting-top', label: 'What waits, on top: the team Safe’s Home, “Pending transactions” right after the round actions, “2 to sign” in the amber chip with Review and its chevron beside it, then its five tokens, the first 28 px under the chip (Q104); no badge on Activity, the block marks what waits', route: '/', seed: waitingHome() },
  { id: 'waiting-top-many', label: 'What waits on top, a Safe of eleven tokens: the block where it was, the eleven under it', route: '/', seed: waitingHome(true) },
  { id: 'waiting-none', label: 'Nothing waits: no block on Home, no badge on Activity, the switcher or the menu', route: '/', seed: nothingWaits },
  { id: 'waiting-badge', label: 'The count badge: on the team Safe’s Home, 1 on the switcher after its chevron (Treasury’s, in your other accounts); none on Activity, the block says “2 to sign”', route: '/', seed: badged() },
  { id: 'waiting-badge-menu', label: 'The count badge in the account menu, from your wallet: 3 on the switcher (in your other accounts), 2 after the team Safe’s name, 1 after “Show all” and its chevron (Treasury’s, under it)', route: '/', seed: badged(true), then: menuOver('[data-testid="token-row"]') },
  { id: 'bar-menu', label: 'The screen bar’s menu open on a team Safe’s home: This Safe (Signers and threshold, Details, Connected sites, Open in Safe’s app), then Settings, Security, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: home, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'bar-menu-wallet', label: 'The screen bar’s menu open on your wallet’s home: This wallet (Connected sites), then Settings, Security, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: pricedWeek, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'bar-copy', label: 'The top bar on the team Safe’s Home (the note of 16 Dec on Q149): the menu control two stacked bars, named “Menu”, its 44 px target; the address line one copy target, the networks’ logos, the short address and the copy icon in one button, “Copy address”: hover or focus it for one tint over the three, a tap anywhere on it copies the whole address, the check in amber and “Copied”; the picture, the name and the chevron open the account menu', route: '/', seed: home },
  { id: 'bar-sticky', label: 'The bar stuck (Max’s note of 16 Dec, “make the top bar with the address frozen”): the team Safe of eleven tokens scrolled down, the switcher and the menu control on top, the tokens going under the bar’s own ground, no rule under it; the name and the short address a step smaller (16 and 14 px), the address line one copy target, a tap on it copies the address and shows the check', route: '/', seed: waitingHome(true), then: scrolledDown },
  // The screen's head sticks with the bar (Max, 17 Dec, Q171: "make the back button section stick on top", Q168: "the back button should stick to the top when scrolling")
  {
    id: 'head-sticky',
    label: 'The head stuck with the bar (Q171): Activity scrolled down, the account, the back control and “Activity” on top, 99 px at 320 px, the history going under them; the row’s 4 px over the head, the body 8 px under it at rest; no rule at the bar’s foot',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: async (db, w) => {
      await home(db, w)
      history(w)
    },
    then: scrolledAt('[data-testid="activity-row"]', 200),
  },
  { id: 'head-sticky-review', label: 'Send’s review scrolled down to its Details (Q168): the back control and “Send ETH” stay on top under the account, the review going under them, the hold in the foot', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: async () => {
    await reviewTo(BOB, true)()
    scrollTo({ top: 400, behavior: 'instant' })
  } },
  { id: 'head-site-bar', label: 'Activity with Uniswap connected: no site bar, as on every screen but Home (Q194); the account and the head on top, the back arrow under the account’s picture, the history 4 px under them', route: `/safe/${CHAIN}/${WALLET}/activity`, seed: siteBar() },
  // Send through the catalog's port (play/catalog-send.tsx; Max, 16 Dec: “for the send, use our design and flow”): your wallet's, then a team Safe's; the hold is a stand-in here
  { id: 'send-list', label: 'Send’s list on your wallet across a build of mainnets: every token it holds on each network, Ethereum’s first (0.42 ETH, 320 USDC, 1,500 FROST, 0.05 WETH), then Arbitrum One’s (0.25 ETH, 1,000 USDC) and Base’s (0.12 ETH, 0.8 WETH), each row with its network’s logo, its value in dollars under its amount where it has a price, and opening the form on its network; “Another token” for a token by its contract', route: `/safe/${CHAIN}/${WALLET}/send`, seed: networksWallet },
  { id: 'send-list-team', label: 'Send’s list on the team Safe: its 1.42 ETH, 2,480 USDC and 0.75 WETH on Sepolia, a test network, so no dollars; each row opening the form on it; “Another token”', route: `/safe/${CHAIN}/${SAFE}/send`, seed: home },
  { id: 'send-amount', label: 'Send’s form on ETH, the amount’s line G5: 0.21 ETH typed; close under the amount’s rule the slider at half, “≈ $675.02”, “Max: 0.42” and the $ switch; “On Sepolia”; “To” with the address book’s button beside it; Review in the foot', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: amountOf('0.21') },
  { id: 'send-book', label: 'Send’s address book open upward over “To” from its button beside the field, the button a cross while it is open: your own accounts first (Treasury), then the address book’s names (Bob, Carol); a tap fills “To”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: weekWithTreasury, then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-naming', label: 'Dave’s address in “To”, which neither your accounts nor the address book know, and “Add to address book” tapped: a name field over the address, “Dave” typed, Save, and the cross that cancels it (Escape too), adding nothing', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: toDave(false) },
  { id: 'send-book-saved', label: 'Saved: “Dave” over the address in “To”, now in the address book', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: toDave(true) },
  { id: 'send-book-contract', label: 'Send’s address book open over “To”, a contract among its entries: “Swap site”, saved from a transaction’s details, with its quiet “Contract” tag after the name', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: weekWithContract, then: () => click('[data-testid="book-button"]') },
  { id: 'send-name-ens', label: 'Send on Ethereum to dave.eth: its address for Ethereum in full under “To”, “dave.eth” over it, “ENS: its address for Ethereum.” under it, and “Add to address book”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('dave.eth') },
  { id: 'send-name-offchain', label: 'Send on Ethereum with carol.cb.id in “To” while ENS gateways for offchain names are switched off in Settings: “carol.cb.id is kept offchain, and ENS gateways are switched off in Settings.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1, false), then: toName('carol.cb.id') },
  { id: 'send-name-expired', label: 'Send on Ethereum with old.eth in “To”, a name whose registration expired in 2023, its old records still answering: refused, “Expired name. Ask for their address.” (#260)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('old.eth') },
  { id: 'send-contract-elsewhere', label: 'Send on Arbitrum One with the team Safe’s address in “To”, a Safe on Ethereum never created on Arbitrum One: “A contract on Ethereum, but not on Arbitrum One. Funds sent may be lost.” under the address (#201)', route: `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`, seed: networksWallet, then: toTeamSafe },
  { id: 'send-review', label: 'Send’s review from your wallet: on a dusk band, “Send 0.01 ETH to”, Bob’s picture with “Bob” (your address book) over his address, “on Sepolia”; “Fee ≤ 0.00022 ETH · $0.71” over “Total at most 0.01022 ETH” in bold; Details open upward: the nonce, the exact amount and the fee’s recipient, the relayer; “Hold to sign and send”, filled amber, a lighter slanted sweep crossing it while held 0.9 s (let go early, it drains back and says “Keep holding”), a stand-in here: after the hold, what follows the signature, “Sending”, “In block 21,345,678”, then “Paid” (the send-paid states)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: reviewTo(BOB, true) },
  { id: 'send-review-ethereum', label: 'Send’s review on Ethereum as it opens, 320 × 600 without scrolling: the dusk band, Bob over his address; “Fee ≤ 0.00022 ETH · $0.71” over “Total at most 0.01022 ETH”; “Send when gas is low”, a check box on one line in the regular weight, unchecked (design option: the relayer doesn’t schedule yet, #290); click it, and the fee in ETH and its dollars each take an amber marker, drawn in and faded (Q229); “Fee options: Normal” and Details closed; “Hold to sign and send” and Change', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: reviewOnEthereum },
  { id: 'send-review-low-gas', label: 'Send’s review on Ethereum, “Send when gas is low” checked (design option: the relayer doesn’t schedule yet, #290): under the box “It waits until gas is low, for up to 7 days. The signed payment has no end date: anyone can still send it until you cancel it, which costs a fee.”; “Fee ≤ 0.000088 ETH · $0.29” over “Total at most 0.010088 ETH”, the fee in ETH and its dollars each marked in amber as the box is checked (Q229); click the box again, and again, to see the marker as it unchecks and checks', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: lowGasChecked },
  { id: 'send-review-arbitrum', label: 'Send’s review on Arbitrum One from your wallet, quoted by the relayer there: 0.01 ETH to Bob (your address book); “Fee ≤ 0.00022 ETH · $0.71” over “Total at most 0.01022 ETH” in bold; no “Send when gas is low”, which is Ethereum’s alone; “Hold to sign and send”, a stand-in here: after the hold, “Sending”, “In block 21,345,678”, then “Paid”; its back step to your wallet’s Home on Ethereum', route: `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`, seed: networksWallet, then: reviewTo(BOB) },
  { id: 'send-review-warning', label: 'Send’s review to an address that looks like Bob’s, his first and last six digits: the look-alike warning, and the hold filled in the danger tone, “Hold to sign and send anyway”, a darker sweep crossing it while held', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: reviewTo(LOOKS_LIKE_BOB) },
  { id: 'send-review-team', label: 'Send’s review from the team Safe, 2 of 3, as your wallet’s (send-review): 0.01 ETH to Bob, “Fee ≤” and “Total at most”, Details with “Signed with: This Safe’s payment key”; the hold “Hold to sign”, as your signature alone doesn’t send it (Q248), a stand-in here: after the hold, team-send-waiting', route: `/safe/${CHAIN}/${SAFE}/send/pick/native`, seed: home, then: reviewTo(BOB) },
  { id: 'send-review-low-eth', label: `Send from your wallet holding 0.0025 ETH, a new wallet’s first balance, 0.0024 ETH to Bob (Q323): Review refused under the form, “${LOW_ETH.said} It holds 0.0025 ETH, and this transaction sends 0.0024 ETH; the fee is up to 0.00022 ETH.”; where the relayer refuses the quote itself, the same without the fee; a token payment leaves out what it sends`, route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: lowEthWeek, then: refusedTo('0.0024') },
  { id: 'send-review-team-low-eth', label: `Send from the team Safe holding 0.0025 ETH, 0.0024 ETH to Bob (Q329): Review refused under the form in the Safe’s words, as a shared Safe pays its own fee, the relayer refunded from its ETH: “${LOW_ETH.shared} It holds 0.0025 ETH, and this transaction sends 0.0024 ETH; the fee is up to 0.00022 ETH.”; your wallet’s Send and a site’s call keep “${LOW_ETH.said}”`, route: `/safe/${CHAIN}/${SAFE}/send/pick/native`, seed: teamLowEth, then: refusedTo('0.0024') },
  // Send's fee options (Q153; design/components.css, 50, "Fee options"), a design option: the catalog's stand-in figures (play/catalog-fees.ts), and what is signed stays the review; the play page's chain standing in for Ethereum, or for Arbitrum One (nameSeed)
  { id: 'send-fees', label: 'Send’s fee options open, Normal (design option: the relayer doesn’t quote speeds yet, so the figures are stand-ins and nothing sends differently): your wallet on Ethereum, 0.01 ETH to Bob; after the fee and “Total at most”, the fold “Fee options: Normal” opened: Speed, Low about 5 min, Normal about 1 min, High about 15 s, each its fee in ETH and dollars; Tip, “−” and “+ tip”; the fold opens upward over the review, “Send when gas is low” under it', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: feesOpen() },
  { id: 'send-fees-high-tip', label: 'Send’s fee options, High and two steps of tip (design option: the relayer doesn’t quote speeds yet): “+1 gwei to the priority fee” and the fee with the tip; the fee line, its dollars and “Total at most” follow; the fold’s summary “Fee options: High, +1 gwei tip”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: feesOpen(['fee-speed-high', '[data-testid="fee-options"][data-choice="high"]'], ['fee-tip-more', '[data-testid="fee-tip"][data-tips="1"]'], ['fee-tip-more', '[data-testid="fee-tip"][data-tips="2"]']) },
  { id: 'send-fees-low-gas', label: 'Send’s review on Ethereum, “Send when gas is low” checked (design option: the relayer doesn’t schedule yet, #290): under the box “It waits until gas is low, for up to 7 days. The signed payment has no end date: anyone can still send it until you cancel it, which costs a fee.”; the fee line and “Total at most” its fee, the fee’s two figures marked in amber; the fold’s summary “Fee options: When gas is low”, the tip off there', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: lowGasChecked },
  { id: 'low-gas-waiting-home', label: 'A payment sent when gas is low waits (Q243; design option: the relayer doesn’t schedule yet, #290): your wallet’s Home on Ethereum shows it as a Safe shows what waits, “Pending transactions” and “1 waiting” in the pending chip; Review goes straight to it, as only one waits (with more, to the list); the same rule on a Safe’s block', route: `/safe/${CHAIN}/${WALLET}`, seed: lowGasWaiting },
  { id: 'low-gas-waiting', label: 'The payment sent when gas is low on its own screen, a stand-in of the wallet’s pending screen (Q243): “Pending transfer”, back to Home; “Already signed”, “It waits until gas is low, for up to 7 days. The signed payment has no end date: anyone can still send it until you cancel it, which costs a fee.”, 0.01 ETH to Bob; Cancel tx, then “Hold to sign the cancellation”, which takes it away and goes Home', route: `/safe/${CHAIN}/${WALLET}/send/waiting`, seed: lowGasWaiting },
  { id: 'send-fees-l2', label: 'Send’s fee options on Arbitrum One (design option: the relayer doesn’t quote speeds yet): 0.01 ETH to Bob, the speeds with shorter waits and the tip; no “Send when gas is low” under the fee', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: feesOpen() },
  // After signing (design/components.css, 53; Max, 22 Dec, D7: “I like D7, but don’t make it that dense - more space and wider”): the stand-in run after the hold
  { id: 'send-paid-blocks', label: 'After signing: the review of 0.01 ETH to Bob held to the end; the 64 characters of the hash shown below, the Safe’s own until the transaction’s is known, floating in a turning field across the width of the screen, clear of the amount, everything else down on the buttons. “Sending” and “Handing it to the relayer.”; “Sent” and “Usually in a block within a minute.”, the field slower and part amber; then “Paid” once it is in a block, “Final in a few minutes.” under it until that block is final: the characters become the transaction hash’s as they fly together into the check. Right of the hash its copy, and now the way to its page on the explorer, its room kept until then. Back to Home, and under it Transaction details, its place held until then; nothing moves', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed(), then: heldToPaid },
  { id: 'send-sending-blocks', label: 'After signing, still sending (setting send:standIn, its end at Sending): the field of hex turning, “Sending” and “Handing it to the relayer.”; Back to Home, and Transaction details not ready yet', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed({ end: 'sending' }), then: heldUntil('[data-testid="pending-kind"]') },
  { id: 'send-sent', label: 'After signing, sent and not in a block yet (setting send:standIn, its end at Sent): the field slower and part amber, “Sent” and “Usually in a block within a minute.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed({ end: 'sent' }), then: heldUntil('[data-phase="sent"]') },
  { id: 'send-failed-blocks', label: 'After signing, a failure (setting send:standIn, its end at Failed): the characters fly together into a cross in the night’s red; “Failed” and “Nothing was sent.”; “Try again” runs it again, to Paid, and Back to Home', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed({ end: 'failed' }), then: heldUntil('[data-testid="done"][data-status="failed"]') },
  { id: 'send-unsent', label: 'After the hold, a payment that failed before the signed payment was saved (setting send:standIn, its end at unsent): the payment’s screen, “Sending” and “Signing it, then on to the relayer.”, then back on the review, “Nothing was sent. Your RPC endpoint didn’t answer.” in red; no hold until Change leads to a fresh review', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed({ end: 'unsent' }), then: heldUntil('[data-testid="error"]') },
  { id: 'send-paid-blocks-still', label: 'After signing with reduced motion (setting send:standIn, still): one still picture a step, then the check at once; nothing moves', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: paidSeed({ still: true }), then: heldToPaid },
  // a shared Safe's send, step by step beside your wallet's (Q300): the proposal, then a co-signer's
  { id: 'team-send-waiting', label: 'After the hold on the team Safe’s Send (send-review-team), the same screen as your wallet’s after its hold (send-sending-blocks): the field of hex turning slowly; “Signing”, then “Waiting for signatures” and “1 of 2 signatures” under it; the Safe tx hash; Back to Home. It stays there until another signer signs', route: `/safe/${CHAIN}/${SAFE}/send/pick/native`, seed: home, then: heldUntil('[data-testid="pending-signatures"]') },
  { id: 'team-cosign-review', label: 'A co-signer’s review of the team Safe’s 0.01 ETH to Bob, proposed by another signer, laid out as Send’s review from your wallet (send-review): “Send ETH”, “Check before you sign”, on the dusk band “Send 0.01 ETH to”, Bob over his address, “on Sepolia”; “Fee ≤ 0.00022 ETH”; then what a shared Safe adds: “1 of 2 signatures” and “Signed by” its proposer; Details with the nonce, the exact amount, the fee’s recipient, “Signed with: This Safe’s payment key” and the Safe transaction hash; “Hold to sign and send”, as your signature completes it (Q248), a stand-in here', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed(), then: () => shown('[data-testid="hold-send"]').then(() => {}) },
  { id: 'team-cosign-paid', label: 'After the co-signer’s hold, as after your wallet’s (send-paid-blocks): “Sending”, “Sent”, then “Paid” once it is in a block, “Final in a few minutes.” under it until that block is final, the characters flying together into the check; the transaction hash, its copy and the way to the explorer; Back to Home, and under it Transaction details, the payment’s details as a row of Activity opens them', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed(), then: cosignToPaid },
  { id: 'team-fee-moved', label: 'After the co-signer’s hold, the relayer refuses the signed fee, as ETH’s price moved: “Not sent”, “2 of 2 signatures”, “ETH’s price moved since you signed.” and under it “Review again at today’s price.”, Review again in the place of Hold to send it again, and Back to Home', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: feeMoved, then: cosignHeldUntil('[data-testid="review-again"]') },
  { id: 'team-fee-moved-review', label: 'Review again tapped: the same 0.01 ETH to Bob at the same nonce at today’s fee, “0 of 2 signatures”, and under the fee “The payment you signed before isn’t cancelled: it can still go through if ETH’s price recovers. …”; its own Hold to sign', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: feeMoved, then: async () => {
    await cosignHeldUntil('[data-testid="review-again"]')()
    await click('[data-testid="review-again"]')
    await shown('[data-testid="again-note"]')
  } },
  { id: 'team-cosign-unsent', label: 'After the co-signer’s hold, a failure before this browser’s signature was saved (setting send:standIn, its end at unsent): back on the review, “Nothing was sent. Your RPC endpoint didn’t answer.” in red in the foot over the hold, which stays, as the transaction is the same', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed({ end: 'unsent' }), then: cosignHeldUntil('[data-testid="error"]') },
  { id: 'team-cosign-sending', label: 'After the co-signer’s hold, still sending (setting send:standIn, its end at Sending), as send-sending-blocks: the field turning, “Sending”, “Handing it to the relayer.”', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed({ end: 'sending' }), then: cosignHeldUntil('[data-testid="pending-kind"]') },
  { id: 'send-sending-behind', label: 'After the co-signer’s hold on the shared Safe’s 0.01 ETH to Bob, the relayer holding it behind the Safe’s earlier transaction (setting send:standIn, its end at Sending, behind nonce 3): “Sending”, and under it “Waits for the Safe’s transaction at nonce 3 to go first.”', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed({ end: 'sending', behind: 3 }), then: cosignHeldUntil('[data-testid="pending-kind"]') },
  { id: 'team-cosign-failed', label: 'After the co-signer’s hold, a payment that failed on chain (setting send:standIn, its end at Failed), as send-failed-blocks: the cross in red, “Failed” and “The payment failed and used the nonce. Check the fee before paying again.”; Back to Home alone, as nothing is left to sign (your wallet’s Try again leads to a new payment)', route: `/safe/${CHAIN}/${SAFE}/tx/${COSIGN_HASH}`, seed: cosignSeed({ end: 'failed' }), then: cosignHeldUntil('[data-testid="done"][data-status="failed"]') },
  // a shared Safe's review as the wallet signs it (screens/transaction.tsx), each of its sentences (Q300)
  { id: 'sign-self-call', label: 'A shared Safe’s queued call to itself, addOwnerWithThreshold, on its review: in the hold’s place, “Winterlock doesn’t sign this. It calls the Safe itself (addOwnerWithThreshold). …”', route: `/safe/${CHAIN}/${SAFE}/tx/${ADD_OWNER_HASH}`, seed: selfCall },
  { id: 'sign-behind', label: 'A shared Safe’s 500 USDC to Carol at nonce 4, opened once handed in, as after its hold: “Sending”, and under it “Waits for the Safe’s transaction at nonce 3 to go first.”', route: `/safe/${CHAIN}/${SAFE}/tx/${WAITING_USDC_HASH}`, seed: handedInBehind },
  { id: 'sign-lost', label: 'A shared Safe’s 0.25 ETH to Bob, its hold pressed and the relayer’s queue gone quiet (#323): its error ending “The relayer may have kept the signature all the same; trying again sends the same signature.”, and “Hold to send it again”', route: `/safe/${CHAIN}/${SAFE}/tx/${WAITING_HASH}`, seed: lostVote, then: cosignHeldUntil('[data-testid="retry-payment"]') },
  { id: 'details', label: 'Details: the team Safe’s address, threshold and nonce, modules, guard and fallback handler', route: `/safe/${CHAIN}/${SAFE}/details`, seed: home },
  { id: 'sites', label: 'Connected sites, from the bar’s menu: the sample site connected to the team Safe', route: `/safe/${CHAIN}/${SAFE}/sites`, seed: withSite },
  { id: 'site-bar-connected', label: 'The site bar on Uniswap (app.uniswap.org), connected to your Winterlock Wallet: Uniswap’s own favicon (cdn.app.uniswap.org/favicon.png, loaded from Uniswap, never kept here) tinted in our duotone, its host and the dusk mark, then Details and Disconnect, the exit (Q110, Q111); the bar 44 px tall, as with Connect; on top, before the balance, scrolling with the screen', route: '/', seed: siteBar() },
  { id: 'site-bar-details', label: 'The site bar’s Details, over the balance: the account Uniswap sees, your Winterlock Wallet on Sepolia, a button with a chevron after the network; no Switch account', route: '/', seed: siteBar(), then: barTaps('site-bar-expand') },
  { id: 'site-bar-details-choose', label: 'Details, the account tapped: the choice of another account for Uniswap, your Winterlock Wallet or the team Safe “Treasury”', route: '/', seed: siteBar(), then: barTaps('site-bar-expand', 'site-bar-account') },
  { id: 'site-bar-other', label: 'Details of Uniswap connected to the team Safe “Treasury”: the same button, a tap chooses another account', route: '/', seed: siteBar({ to: 'treasury' }), then: barTaps('site-bar-expand') },
  { id: 'site-bar-connect', label: 'Uniswap not connected: its icon, its host and Connect, a quiet chip at the row’s end (Max: “way smaller”); the bar as tall as connected, 44 px', route: '/', seed: siteBar({ to: null }) },
  { id: 'site-bar-connect-wallet', label: 'Connect from the site bar, 1: the wallet, over the balance; your Winterlock Wallet or the team Safe “Treasury”, the one on screen chosen', route: '/', seed: siteBar({ to: null }), then: barTaps('site-bar-connect') },
  { id: 'site-bar-connect-network', label: 'Connect, 2: the network as a build of mainnets offers it, Ethereum, Arbitrum One and Base, each with its logo (Q112)', route: '/', seed: siteBar({ to: null, mainnets: true }), then: barTaps('site-bar-connect', 'site-bar-next') },
  { id: 'site-bar-connect-gets', label: 'Connect, 3: what Uniswap gets, your Winterlock Wallet on Ethereum with its logo: “Sees this account’s address and balances. Asks you before anything is signed or sent.”, then Connect', route: '/', seed: siteBar({ to: null, mainnets: true }), then: barTaps('site-bar-connect', 'site-bar-next', 'site-bar-next') },
  { id: 'site-bar-connect-safe', label: 'Connect with the team Safe “Treasury”, a Safe on one network: Next goes from the wallet straight to what Uniswap gets, Sepolia shown there (Q92)', route: '/', seed: siteBar({ to: null }), then: barTreasury },
  { id: 'site-bar-long', label: 'A long host, connect.wallet.app.example.org.claim-rewards.example, on two lines: its first labels cut, “…” in their place, its registrable domain claim-rewards.example never cut; at 320 px (#site-bar-long&w=320) “…app.example.org.” over “claim-rewards.example”, at 360 “…wallet.app.example.org.” over it; no underline (Q110)', route: '/', seed: siteBar({ origin: LONG_SITE }) },
  { id: 'site-bar-long-full', label: 'The long host tapped: the whole host in its tip, as a hover shows it too; open it at 320 px (#site-bar-long-full&w=320)', route: '/', seed: siteBar({ origin: LONG_SITE }), then: () => click('.site-bar__term [data-testid="site-bar-host"]') },
  { id: 'home-empty', label: 'Home, priced as on mainnet: first open, nothing held, ETH, USDT and USDC at $0', route: '/', seed: pricedWallet(true) },
  { id: 'home-funded', label: 'Home, priced as on mainnet: funds just in, the total in dollars, its 24 hours and 30 days', route: '/', seed: pricedWallet(false) },
  { id: 'home-week', label: 'Home, priced as on mainnet: a week later, a token without a price, Activity; no tips on the balance and its change; the range in the change’s words, “24h” underlined, a click steps on to 1W, 1M, 24h', route: '/', seed: pricedWeek },
  { id: 'home-usdt', label: 'Home, priced as on mainnet: 250 USDT in from outside, never seen here, listed with its value', route: '/', seed: pricedUsdt },
  {
    id: 'home-spam',
    label: 'Home, priced as on mainnet: the week’s wallet sent three tokens that look like spam, “Visit claim-xyz.com”, a USDТ with a Cyrillic Т and AIRDROP with no decimals; FROST stays in the list, the three under “Other tokens (3)”, out of the balance',
    route: '/',
    seed: pricedSpam,
  },
  { id: 'home-eth-dust', label: 'Home in ETH, as on a test network: the wallet holds 1 wei, so the poster reads “< 0.00001 ETH”, the exact amount in its title', route: '/', seed: ethDust },
  { id: 'home-hidden', label: 'Home, priced as on mainnet: the 250 USDT from outside hidden on its page, under “Hidden tokens (1)”, the balance without it', route: '/', seed: usdtHidden },
  // Loading placeholders and the quiet refresh (design/components.css, 59; Max's pick of 21 Dec, Option A and the zero-jump construct)
  { id: 'home-loading', label: 'Home’s first read, priced as on mainnet (59, Option A): nothing answers, so every slot holds its place: the “$” in its place and the figure two blocks, its line a muted block, the band flat and crossed by the light, Send, Receive and Activity ready to use, what waits with its count a placeholder chip (the badge counted 2 to sign), three token rows of placeholders', route: '/', seed: neverRead(async (db, w) => (await badged()(db, w), pricedAsMainnet())) },
  { id: 'home-refresh', label: 'Back on Home from Activity (59, the quiet refresh): the last-known balance, band, what waits and tokens at once, as content, never placeholders; the refresh line along the band’s top edge while they are read again; nothing answers, so the line stays', route: '/', seed: pricedBadged, then: backHome(false) },
  { id: 'home-refresh-marked', label: 'The same, the team Safe’s ETH up 0.3 meanwhile: 2 s on the reads come back, the line goes, and only the balance, its change and the ETH row’s amount and value take the amber marker, once', route: '/', seed: pricedBadged, then: backHome(true) },
  { id: 'home-refresh-failed', label: 'Back on Home from Activity while the network doesn’t answer: the last-known balance stays, and the line under it says “Not up to date: read at” the time it was read, in the place of its change, so nothing above the tokens moves; the same on what waits; over the tokens which network couldn’t be read, and Try again', route: '/', seed: pricedBadged, then: backHomeDown(SAFE, 'pending-count', (w) => [w.chain]) },
  { id: 'home-network-failed', label: 'Back on your wallet’s Home across three networks while Base alone doesn’t answer: its last amounts stay in the total and in its rows, the line under the total names Base and when it was read; Ethereum’s and Arbitrum One’s are current', route: '/', seed: networksWallet, then: backHomeDown(WALLET, 'held-usdc', (w) => [w.base.chain]) },
  { id: 'home-network-never', label: 'Your wallet’s Home opened for the first time across three networks while Base alone doesn’t answer (#385): the total and the rows of Ethereum and Arbitrum One, and over the tokens “Base couldn’t be read. Its amounts aren’t in the total.” with Try again', route: '/', seed: async (db, w) => (await networksWallet(db, w), void w.base.chain.intercept(() => Promise.reject(new Error('the stand-in is down')))) },
  { id: 'home-first-failed', label: 'Home opened for the first time while nothing answers (#385): why, and Try again', route: '/', seed: async (db, w) => (await networksWallet(db, w), [w.chain, w.arb.chain, w.base.chain].forEach((c) => c.intercept(() => Promise.reject(new Error('the stand-in is down'))))) },
  { id: 'home-network-hangs', label: 'Home’s first read across three networks while Base alone hangs: Ethereum’s and Arbitrum One’s rows show as they come; the total holds its place until every network has answered or given up, so it never shows a part as the whole', route: '/', seed: async (db, w) => (await networksWallet(db, w), void w.base.chain.intercept(() => new Promise(() => {}))) },
  { id: 'home-tokens-hang', label: 'Home’s first read while every token read hangs: the ETH row as soon as its own read is in, two rows’ places held under it; Send, Receive and Activity ready to use', route: '/', seed: async (db, w) => (await networksWallet(db, w), tokensHang(w)) },
  { id: 'home-figure-poster', label: 'Home’s first read, a balance at the poster size, 72 px (0.1 ETH, “$” and three digits): the placeholders, then the figure on the same line, nothing under it moved', route: '/', seed: figureHome({ eth: parseEther('0.1'), usdc: 0n, weth: 0n }) },
  { id: 'home-figure-long', label: 'Home’s first read, a balance at the long size, 48 px: the figure at the foot of the poster size’s line (30, the steady line), the line under it and everything below where the placeholders stood', route: '/', seed: figureHome() },
  { id: 'home-figure-longer', label: 'Home’s first read, a balance at the longer size, 24 px, as a test network shows it, in ETH (123,456,789.5 ETH): the figure at the foot of the poster size’s line, nothing under it moved', route: '/', seed: figureHome({ eth: parseEther('123456789.5') }, false) },
  { id: 'home-back-settings', label: 'Home, then Settings, then back by Settings’ back control: the long balance and all of Home at once where they stood, read again behind the refresh line; never “Opening…”', route: '/', seed: figureHome(), then: backFromSettings },
  { id: 'token-loading', label: 'A token’s page, its first read, priced as on mainnet (59): USDC’s logo as the route names it, the figure and its unit two blocks, its value and its price lines muted blocks, the token’s band flat and crossed by the light, Receive ready to use; the page token-usdc shows once read, by its route with the network named', route: `/safe/${CHAIN}/${WALLET}/token/${USDC}/${CHAIN}`, seed: neverRead(pricedWeek) },
  { id: 'activity-loading', label: 'Activity’s first read (59): a day of four rows not read yet in the list’s place, the date, the art, the kind’s icon, the title, the amount, the picture, who and when each a placeholder, lit one row after another', route: `/safe/${CHAIN}/${SAFE}/activity`, seed: neverRead(async (db, w) => (await home(db, w), history(w))) },
  { id: 'activity-loading-names', label: 'Activity read, an ENS name still read (59): the 1,500 FROST row with a muted block where dave.eth comes, the rest of the row in words, the row busy; the same on the site’s call that failed, its address looked up too; Carol, Bob and your Winterlock Wallet by name', route: `/safe/${CHAIN}/${SAFE}/activity`, seed: namesHeld },
  { id: 'networks-home', label: 'Home across a build of mainnets’ three networks (#195): your wallet on Ethereum, Arbitrum One and Base, the dollar total over all three; each row the network’s logo on the token’s, its name in the logo’s tip and for a screen reader, never under the symbol, the symbol over its change (Max’s Q121, decided); the three logos stacked in the bar', route: '/', seed: networksWallet },
  { id: 'networks-same-token', label: 'The same token on two networks (Q62): USDC on Ethereum and USDC on Arbitrum One, two rows, each with its network’s logo on the token’s, its name in the logo’s tip', route: '/', seed: sameToken },
  { id: 'networks-menu', label: 'The account menu across a build of mainnets (Q63): a row an address, your wallet one row with three logos, Treasury on Ethereum and Arbitrum One with two, the other Safes on Ethereum', route: '/', seed: networksMenu, then: menuOver('[data-testid="token-row"]') },
  { id: 'networks-signers-differ', label: 'A team Safe whose signers differ between networks (Q63): 2 of 3 on Ethereum, 1 of 2 on Arbitrum One; “Signers differ between networks” under its tokens, each network’s logo, name and signers', route: '/', seed: networksDiffer },
  { id: 'networks-held-apart', label: 'Funds where a team Safe doesn’t stand (#200): the sample’s Safe on Ethereum alone, 250 USDC sent to its address on Arbitrum One; after its tokens under “Not in the balance”, out of the total, the row opening nothing, and one note: “No Safe is set up at this address on Arbitrum One, so these funds can’t be moved yet.”', route: '/', seed: networksHeldApart },
  { id: 'networks-token', label: 'A token’s page naming its network (Q112): your 0.05 WETH on Ethereum, the network’s logo and name in its facts', route: `/safe/${CHAIN}/${WALLET}/token/${WETH}`, seed: networksWallet },
  { id: 'networks-token-other', label: 'A token on another network than the one Home acts on (#195): your 1,000 USDC on Arbitrum One, from its row on Home; the page and its back step on your wallet’s Home on Ethereum, its facts on Arbitrum One, Send off as on every page here (“Signing unavailable here”); the stablecoin’s price up from the band’s foot under the glow, where the blue hour’s band read as a flag (Q124), its 0.01 % steps shown and its range in the band’s tip', route: `/safe/${CHAIN}/${WALLET}/token/${L2_TOKENS[42161].usdc}/42161`, seed: networksWallet },
  { id: 'token-alpenglow', label: 'A token’s page, its band in the alpenglow’s duotone (Max’s Q124): your 0.25 ETH on Arbitrum One, its price over the range as the ridge, the lowest point on the band’s foot; no “Price as of”, each fact one line, the page whole at 320 × 600', route: `/safe/${CHAIN}/${WALLET}/token/native/42161`, seed: networksWallet },
  { id: 'networks-token-safe', label: 'The team Safe’s 500 USDC on Arbitrum One, where its signers differ (Q63): its page on the Safe’s Home on Ethereum, back to it, never to a Home on Arbitrum One where the Safe isn’t joined; Send off, “Signing unavailable here”, as on every token page here', route: `/safe/${CHAIN}/${SAFE}/token/${L2_TOKENS[42161].usdc}/42161`, seed: networksDiffer },
  { id: 'networks-receive', label: 'Receive across a build of mainnets (Q64, D since Q302): the QR code (200 px), “Winterlock Wallet” over your wallet’s address beside its picture, as Send names it, the copy icon beside it, the one thing that copies (a double-click selects the whole address); then Ethereum, Arbitrum One and Base in a row of grey logos and names, “Same address. Send only on these networks.”; it can receive on one before it exists there', route: `/safe/${CHAIN}/${WALLET}/receive`, seed: networksWallet },
  { id: 'networks-receive-safe', label: 'Receive for a team Safe (Q64, D since Q302): “Safe” over its address, no # badge; only the networks where it stands, Ethereum and Arbitrum One, never Base, each its grey logo and name', route: `/safe/${CHAIN}/${SAFE}/receive`, seed: networksDifferKept },
  { id: 'token-usdc', label: 'A token’s page, priced as on mainnet: your 320 USDC, its price and its change, the price over the range on the token’s band in the alpenglow’s duotone, the contract and the network', route: `/safe/${CHAIN}/${WALLET}/token/${USDC}`, seed: pricedWeek },
  {
    id: 'token-stable-week',
    label: 'A stablecoin’s week of tiny moves (Max, 15 Dec: “a more sensetive line to cover like 0.01% drops”): the team Safe’s 2,480 USDC over 1W, between $0.9997 and $1.0001; the band scaled to the price’s own range in steps of 0.01 %, ten at least, so each 0.01 % is a step of 3.2 px; “Range $0.9997 to $1.0001” in the band’s tip and for a screen reader',
    route: `/safe/${CHAIN}/${SAFE}/token/${USDC}`,
    seed: async (db, w) => {
      await home(db, w)
      pricedAsMainnet()
      await putRange(db, '1w')
    },
  },
  { id: 'token-eth', label: 'A token’s page, priced as on mainnet: your 0.42 ETH, its price over the range on the token’s band in the alpenglow’s duotone, the network’s own coin, no contract', route: `/safe/${CHAIN}/${WALLET}/token/native`, seed: pricedWeek },
  {
    id: 'token-hover',
    label: 'A token’s line read at a point (Max, 16 Dec, Q142): your 0.42 ETH over 1W, the pointer parked mid-line: a hairline and a dot on the line, the day at the band’s top, and the price line that day’s price with its change from the week’s start. Move the pointer along the line, or focus it and use the arrow keys; off it, the page returns to now. The page naming its network, Home’s own, so the route is this state’s alone',
    route: `/safe/${CHAIN}/${WALLET}/token/native/${CHAIN}`,
    seed: async (db, w) => {
      await pricedWeek(db, w)
      await putRange(db, '1w')
    },
    then: async () => {
      const band = await shown('[data-testid="horizon"][role="slider"]')
      const line = band.querySelector('.horizon__line')!.getBoundingClientRect()
      band.dispatchEvent(new PointerEvent('pointermove', { bubbles: true, pointerType: 'mouse', clientX: line.left + line.width / 2, clientY: line.top + line.height / 2 }))
    },
  },
  { id: 'token-unpriced', label: 'A token’s page: 1,500 FROST, a token without a price: “No price, so not in your dollar balance.” (Q116), no chart; the contract and the network', route: `/safe/${CHAIN}/${WALLET}/token/${FROST}`, seed: pricedWeek },
  { id: 'token-dust', label: 'A token’s page: the team Safe’s 0.000000000001 ETH, on a test network, the poster “< 0.00001 ETH”, the exact amount in its title', route: `/safe/${CHAIN}/${SAFE}/token/native`, seed: safeDust },
  {
    id: 'token-huge',
    label: 'A token’s page: 1,234,567,890 SHIB in from outside, a token without a price; at 320 px (&w=320) the figure on one line at the longer size, 24 px, its unit at 24 too; the exact amount in its title',
    route: `/safe/${CHAIN}/${WALLET}/token/${SHIB}`,
    seed: pricedShib,
  },
  { id: 'token-hidden', label: 'A token’s page: the 250 USDT, hidden: “Hidden from Home and your balance.” over “Show this token”', route: `/safe/${CHAIN}/${WALLET}/token/${USDT}`, seed: usdtHidden },
  {
    id: 'flat-token-usdc',
    label: 'The flat wallet’s token page, ours, as the tester build shows it (Q325, #328): your 320 USDC on Ethereum, priced as on mainnet; its value, the price with its change and the range, the price over the range on the token’s band, read by hover, drag or the arrow keys (Q142); Send on, to Send’s form on USDC; Receive; the network and the contract; at the foot Activity, the wallet’s own, filtered to USDC, and Hide this token',
    route: `/safe/${CHAIN}/${WALLET}/token/${USDC}/${CHAIN}`,
    seed: flatTesterWeek,
  },
  {
    id: 'flat-token-unlisted',
    label: 'The flat wallet’s token page as the test networks’ build shows it: 1,500 FROST on Sepolia, a token the wallet doesn’t list: “Test tokens have no price.”, no chart; Send off with Send’s own line, “This wallet sends ETH and its listed tokens only.”; Receive, the network and the contract, Activity and Hide this token',
    route: `/safe/${CHAIN}/${WALLET}/token/${FROST}/${CHAIN}`,
    seed: flatTestnetWeek,
  },
  {
    id: 'token-spam',
    label: 'A token’s page: “Visit claim-xyz.com”, a symbol the app doesn’t show, so titled “tokens”; under “Other tokens” on Home as it looks like spam, and “Show this token”',
    route: `/safe/${CHAIN}/${WALLET}/token/${SPAM.visit}`,
    seed: pricedSpam,
  },
  { id: 'receive', label: 'Receive (D, Q302): the QR code (200 px), “Winterlock Wallet” over its address beside its picture with the # badge, as Send names it, the copy icon beside it, the one thing that copies (a double-click selects the whole address, a copy by hand gives it without line breaks); then Sepolia’s logo and name, “Send only on Sepolia.”', route: `/safe/${CHAIN}/${WALLET}/receive`, seed: wallet },
  { id: 'move-in', label: 'I have a wallet: move your funds in; Receive’s address with the small QR code and the copy icon, then Go to your wallet', route: `/safe/${CHAIN}/${WALLET}/receive/move`, seed: wallet },
  {
    id: 'activity',
    label: 'Activity: the team Safe’s history, by name: 0.5 ETH from Carol and 200 USDC to Bob (your address book), 0.2 ETH from your Winterlock Wallet, 1,500 FROST from dave.eth (ENS; the token’s details from the chain), your signer added, a site’s call that failed',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: async (db, w) => {
      await home(db, w)
      history(w)
    },
  },
  // A transaction's details (design/components.css, 52; Max, 16 Dec; A, the plain list, Q162), each
  // opened from its row in Activity
  ...DETAILS.map((d) => ({
    id: `activity-detail-${d.kind}`,
    label: `A transaction’s details opened from its row in Activity, the head over the facts in groups: ${d.what}`,
    route: d.kind === 'swap' || d.kind === 'failed' ? `/safe/${CHAIN}/${WALLET}/activity` : `/safe/${CHAIN}/${SAFE}/activity`,
    seed: d.seed,
    then: openRow(d.label, d.fold),
  })),
  ...BOOK_STATES,
  // Security, from the bar's menu (design/components.css, 54): the list, This browser's lock, auto-lock and password, and every change to its end (play/states-security.ts)
  ...SECURITY_STATES,
  ...JOIN_STATES,
  ...CHECK_STATES,
  ...TEAM_LOOK_STATES,
  // Unlocking with a passkey (play/states-passkey.ts): the setup's choice (1B) and the passkey's lock (2A6)
  ...PASSKEY_STATES,
  {
    id: 'activity-detail-book-contract',
    label: 'A transaction’s details, the site’s call that failed: its contract, which nothing names, offered for the address book (A); an entry saved from here is tagged “Contract”',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: bookSeed,
    then: bookAt(SITE_CALL),
  },
  {
    id: 'activity-detail-book-contract-saved',
    label: 'The same, saved as “Swap site”: the name over the contract’s address, the offer gone; in the address book with its “Contract” tag (send-book-contract)',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: bookSeed,
    then: bookAt(SITE_CALL, { saved: 'Swap site' }),
  },
  {
    id: 'activity-book-saved',
    label: 'Activity after dave.eth was saved as “Dave” from his transaction’s details: the row’s name “Dave”, the address book’s, where it said dave.eth',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: bookSeed,
    then: async () => {
      await bookAt(DAVE_IN, { ens: true, saved: 'Dave' })()
      await click('a.screen-bar__back')
      await shown('[data-testid="activity-row"]')
    },
  },
  {
    id: 'activity-swap',
    label: 'Activity: your Winterlock Wallet’s week, a swap through a site two hours ago, 0.05 ETH paid and 160.12 USDC back',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: async (db, w) => {
      await pricedWeek(db, w)
      walletSwap(w)
    },
  },
  {
    id: 'activity-ledger',
    label: 'Activity, every row on one grid: the kind’s icon, the title and the amount on its first line; the party’s picture, its name or its short address and the time on its second; each in the same place on every row. The team Safe’s History alone (A, Q148: what waits is on Home’s block and the waiting screen): received, sent, your signer added, a call that failed, 1,500 FROST (a letter disc); every row its network’s logo on the art’s bottom-right corner but your signer added, as no signer or threshold change carries one (Q130); the filter’s quiet funnel at the end of the first day’s line, in its colour',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: activityList(true),
  },
  {
    id: 'activity-ledger-history',
    label: 'Activity, A, the ledger, History alone: your Winterlock Wallet’s day, two swaps (0.05 ETH for 160.12 USDC, 41.86 USDC for 0.0278 WETH), their two logos from bottom left to top right, clear of the network’s logo (Q130), each what left after its minus where every row has its amount and “for” what came in where every row has its party, the time where every row has it; the filter’s quiet funnel at the end of “Today”’s line; a call that moved nothing, one that failed, 1,234.56 USDC and 1,234,567,890 SHIB in; at 320 px (&w=320) the SHIB’s amount in compact notation',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: activityList(false),
  },
  {
    id: 'pending-a-home',
    label: 'Where waiting transactions live, A, picked (Q126, Q148): Activity is History alone; what waits lives on Home’s block and the waiting screen. The team Safe’s Home: “Pending transactions” with no rule under it (Q157), then “2 to sign” in the amber chip and “1 waiting” in the violet one, its rule the stronger violet so the two pair (Q147), 8 px apart, Review and its chevron 12 px after them, 260 of 272 px at 320 px (&w=320); no badge on Activity, the block marks what waits',
    route: '/',
    seed: teamWaits(),
  },
  {
    id: 'pending-a-review',
    label: 'A (Q126): what Review opens, the waiting screen: the two transfers that wait for your signature, 1 of 2 signatures each, each in its own amber-tinted box with the amber dot at the end of its first line (Q148, Q157: the dot only); the site’s call you signed, 1 of 2, including yours, a plain row with “waiting” in the violet chip where the dot sits on yours (Q157)',
    route: `/safe/${CHAIN}/${SAFE}/waiting`,
    seed: teamWaits(),
  },
  {
    id: 'pending-a-activity',
    label: 'A (Q126, Q148): Activity, History alone: received, sent, your signer added, a call that failed, 1,500 FROST in; the filter’s funnel at the end of the first day’s line. What waits, for your signature or on the other signers, is off Activity, on Home’s block and the waiting screen. Rows 4 px apart, each with its network’s logo but your signer added (Q130)',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: teamWaits(),
  },
  {
    id: 'pending-a-none',
    label: 'A (Q126), nothing waits: the team Safe’s Home, no block and no badge on Activity; its Activity, History alone',
    route: '/',
    seed: teamWaits(true),
  },
  {
    id: 'pending-a-chips-waiting',
    label: 'A, a chip for each, nothing to sign (Q135): “1 waiting” alone in violet, its rule the stronger violet (Q147), Review and its chevron after it; the chip 12 px under “Pending transactions”',
    route: '/',
    seed: othersWait,
  },
  {
    id: 'pending-a-networks',
    label: 'Home’s block across a build of mainnets (#195): the team Safe’s Home on Ethereum, where 2 wait for your signature and 1 on the other signers, and on Arbitrum One 3 more for your signature, as the count badge counts them; “5 to sign” in amber and “1 waiting” in violet, and Review opens Arbitrum One’s waiting screen, which has the most for you to sign',
    route: '/',
    seed: waitsOnTwo,
  },
  {
    id: 'pending-a-networks-review',
    label: 'What Review opens from pending-a-networks: the team Safe’s waiting screen on Arbitrum One, its three payments to Carol, her name from your address book before her picture and short address, each in its own amber-tinted box with the dot, 1 of 2 signatures each; its back step to the Home on Ethereum that Review was on',
    route: `/safe/42161/${SAFE}/waiting/home/${CHAIN}`,
    seed: waitsOnTwo,
  },
  {
    id: 'activity-long',
    label: 'Activity: your Winterlock Wallet’s week with long amounts in, 1,234.56 USDC from Carol an hour ago and 1,234,567,890 SHIB from an exchange two hours ago',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: pricedLong,
  },
  {
    id: 'activity-networks',
    label: 'Activity across a build of mainnets’ three networks (#195): your wallet’s week on Ethereum, 0.25 ETH and 1,000 USDC on Arbitrum One, 0.12 ETH and 0.8 WETH on Base, one list newest first, each row its network’s logo on the art’s bottom-right corner (Q130); at the end of “Today”’s line the filter’s quiet funnel; the three logos stacked in the bar',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
  },
  {
    id: 'activity-networks-network',
    label: 'Activity filtered by network: Arbitrum One alone, its 1,000 USDC and 0.25 ETH, each row still with its network’s logo (Q130); the funnel at the end of “Today”’s line marked with its dot, its name and tip “Filter: Arbitrum One”; no line names the filter',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterBy('42161'),
  },
  {
    id: 'activity-networks-token',
    label: 'Activity filtered by token: USDC on Arbitrum One, its 1,000 USDC alone; the funnel at the end of “Today”’s line marked with its dot, its name and tip “Filter: Arbitrum One, USDC”',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterBy(`42161:${getAddress(L2_TOKENS[42161].usdc)}`),
  },
  {
    id: 'activity-networks-menu',
    label: 'Activity’s filter menu open, hanging from the funnel at the end of “Today”’s line, its end edge on the button’s: “Network”, All networks checked, Ethereum, Arbitrum One and Base with their logos; under a rule “Token”, All tokens checked, then each token the list moved on its network, the network’s name muted after its symbol',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterBy(),
  },
  {
    id: 'activity-networks-down',
    label: 'Activity across three networks with Base’s Safe’s Transaction Service not answering: at the top “Base: Safe’s Transaction Service didn’t answer.” with its logo and “Try again”; Ethereum’s and Arbitrum One’s rows listed',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(true),
  },
  {
    id: 'activity-networks-hangs',
    label: 'Activity across three networks while Base’s Safe’s Transaction Service hangs (#386): after 2 seconds Ethereum’s and Arbitrum One’s rows, by time, under “Still reading Base…” with its logo; once Base gives up (20 seconds) its own line says so, with “Try again”',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: async (db, w) => {
      await acrossNetworks()(db, w)
      serviceHangs(chainById(8453).service!)
    },
  },
  {
    id: 'activity-networks-team',
    label: 'Activity of a team Safe on two networks (Q130): its History alone (A, Q148), on Ethereum and 500 USDC from Carol on Arbitrum One two hours ago, one list; every row carries its network’s logo but your signer added, as no signer or threshold change does. Filtered to one network, the logos stay',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: teamOnTwo,
  },
  {
    id: 'activity-filter-dot',
    label: 'Activity’s filter while it filters, the dot (decided; inverted and a count are gone): filtered to USDC on Arbitrum One, the funnel at the end of “Today”’s line in “Today”’s colour with a dot of it on its top-right corner',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterBy(`42161:${getAddress(L2_TOKENS[42161].usdc)}`),
  },
  {
    id: 'activity-filter-menu',
    label: 'Activity filtered by Arbitrum One, its filter’s menu open again: “Clear the filter” first, a rule, then the networks, Arbitrum One checked, and Arbitrum One’s tokens',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterThenOpen('42161'),
  },
  ...FLAT_ACTIVITY_STATES,
  { id: 'owners', label: 'Signers and threshold: the team Safe’s three', route: `/safe/${CHAIN}/${SAFE}/owners`, seed: home },
  { id: 'safe-check', label: 'Check the team Safe’s signers, 2 of 3', route: `/safe/${CHAIN}/${SAFE}/check`, seed: sampleSigner },
  { id: 'safe-check-unknown', label: 'The check cannot classify one of three required signers', route: `/safe/${CHAIN}/${ALL_SIGN_SAFE}/check`, seed: sampleSigner },
  { id: 'join-replace', label: 'Check a Safe with two keys and identify the key that has signed', route: `/safe/${CHAIN}/${NOT_LISTED.keys}/check`, seed: sampleSigner },
  {
    id: 'join-reading',
    label: 'Waiting for the Safe’s signer list',
    route: `/safe/${CHAIN}/${NOT_LISTED.keys}/check`,
    seed: async (db, w) => {
      await sampleSigner(db, w)
      checkStalls(w, NOT_LISTED.keys, 'stall')
    },
  },
  {
    id: 'join-check-failed',
    label: 'The signer check failed after a refused RPC read',
    route: `/safe/${CHAIN}/${NOT_LISTED.keys}/check`,
    seed: async (db, w) => {
      await sampleSigner(db, w)
      checkStalls(w, NOT_LISTED.keys, 'refuse')
    },
  },
  { id: 'join-replace-two', label: 'Check a 2 of 3 Safe with three ordinary keys', route: `/safe/${CHAIN}/${NOT_LISTED.threeKeys}/check`, seed: sampleSigner },
  {
    id: 'join-replace-raise',
    label: 'Check a 2 of 3 Safe with one verified signer and two ordinary keys',
    route: `/safe/${CHAIN}/${NOT_LISTED.teammate}/check`,
    seed: sampleSigner,
  },
  { id: 'join-quorum', label: 'Two verified signers and one ordinary key, 2 of 3. The Safe earns the badge.', route: `/safe/${CHAIN}/${NOT_LISTED.quorum}/check`, seed: sampleSigner },
  { id: 'join-add', label: 'Check a 3 of 3 Safe that requires its verified signer', route: `/safe/${CHAIN}/${NOT_LISTED.teammateAllSign}/check`, seed: sampleSigner },
  { id: 'join-add-cant-tell', label: 'Check a Safe with an unrecognized implementation', route: `/safe/${CHAIN}/${NOT_LISTED.unofficial}/check`, seed: sampleSigner },
  {
    id: 'locked',
    label: 'Locked, the password the lock (2A6 as the passkey’s, Q320): the top strip, the # mark and “Winterlock”, “Locked” muted; the tinted band, “Welcome back”, “Your password” and Unlock; “Can’t unlock?” beside Feedback; the turning mark under them. No reason line',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db)
    },
  },
  {
    id: 'locked-idle',
    label: 'Locked by the auto-lock: the same lock as Locked, as Lock says no reason (Q320)',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db)
    },
  },
  {
    id: 'locked-restart',
    label: 'Locked after the browser restarted: the same lock as Locked, as Lock says no reason (Q320)',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db)
      // the browser session ended: storage.session is empty
      await (globalThis as any).chrome.storage.session.remove(null)
    },
  },
  { id: 'settings', label: 'Settings, unlocked: networks, the relayer, outside services, this browser’s storage last; the version is in the bar’s menu', route: '/settings', seed: home },
  {
    id: 'settings-notify',
    label: 'Settings, Notifications: the toolbar icon counts what waits; the browser allows notifications here, so “Tell me when a transaction waits for me” turns on and says Saved (elsewhere it refuses, as when they are blocked)',
    route: '/settings',
    seed: async (db, w) => {
      await home(db, w)
      browserAllows(true)
    },
    then: notifications,
  },
  {
    id: 'settings-notify-off',
    label: 'Settings, Notifications with Safe’s Transaction Service switched off: no count and no notification, “Switch it on” goes to the service',
    route: '/settings',
    seed: async (db, w) => {
      await home(db, w)
      await setServiceOn(db, SAFE_SERVICE_ID, false)
    },
    then: notifications,
  },
  { id: 'site-connect', label: 'A site asks to connect, in the site bar’s steps (#261): app.example.org’s letter disc and host on top, then the wallet: your Winterlock Wallet or the team Safe, the one chosen picked; Next and Cancel', route: '/', seed: home, then: ask(SITE, 'eth_requestAccounts') },
  { id: 'site-connect-wallet', label: 'A site asks to connect: your wallet alone, nothing to choose, its row with no radio; Next and Cancel', route: '/', seed: walletAlone, then: ask(SITE, 'eth_requestAccounts') },
  { id: 'site-ask-wallet', label: 'Uniswap asks to connect by itself (#261), in the site bar’s steps and words, 1: its tinted favicon and host on top, as the bar shows them; the wallet, your Winterlock Wallet or the team Safe “Treasury”, the one on Home picked; Next and Cancel, which refuses the request', route: '/', seed: siteBar({ to: null }), then: siteAsk(UNISWAP) },
  { id: 'site-ask-network', label: 'Uniswap’s own request, 2: the network as a build of mainnets offers it, Ethereum, Arbitrum One and Base, each with its logo; Next, Back and Cancel', route: '/', seed: siteBar({ to: null, mainnets: true }), then: siteAsk(UNISWAP, 'site-bar-next') },
  { id: 'site-ask-gets', label: 'Uniswap’s own request, 3: what Uniswap gets, your Winterlock Wallet on Ethereum: “Sees this account’s address and balances. Asks you before anything is signed or sent.”, then Connect, Back and Cancel', route: '/', seed: siteBar({ to: null, mainnets: true }), then: siteAsk(UNISWAP, 'site-bar-next', 'site-bar-next') },
  { id: 'site-ask-other-network', label: 'Uniswap asks to connect on Arbitrum Sepolia, which the team Safe “Treasury” isn’t on (Sepolia alone): Treasury picked, the network step shows its one network and “The site asked for Arbitrum Sepolia. This account isn’t on it.”; your Winterlock Wallet, on it, would skip the step', route: '/', seed: siteBar({ to: null, networks: [CHAIN, ASKED_NETWORK] }), then: siteAskOther },
  { id: 'site-ask-long', label: 'A long host asks to connect: connect.wallet.app.example.org.claim-rewards.example on top by the bar’s rule, two lines at most, its registrable domain claim-rewards.example never cut; with the row’s whole width, 264 px at 320, it shows whole, “connect.wallet.app.example.org.” over “claim-rewards.example”, where the bar, with Connect beside it, cuts its first labels', route: '/', seed: siteBar({ to: null, origin: LONG_SITE }), then: siteAsk(LONG_SITE) },
  { id: 'phishing', label: 'Phishing warning: a listed site', route: '/', seed: home, then: ask(LISTED, 'eth_requestAccounts') },
  {
    id: 'check',
    label: 'Check before signing: a site’s transaction, pinned',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_sendTransaction', [{ from: SAFE, to: PAYEE, value: toHex(parseEther('0.05')) }]),
  },
  {
    id: 'batch',
    label: 'A site pays Bob and Carol together (wallet_sendCalls)',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'wallet_sendCalls', [PAY_BOB_AND_CAROL]),
  },
  {
    id: 'batch-sign',
    label: 'The batch’s own screen: Bob and Carol paid in one transaction',
    route: '/',
    seed: withSite,
    then: async () => {
      await ask(SITE, 'wallet_sendCalls', [PAY_BOB_AND_CAROL])()
      // a request that opened by itself takes a press only after a moment (dapp-ask.tsx, AskGuard)
      await shown('[data-testid="dapp-guard"][data-guard="off"]')
      await click('[data-testid="batch-add"]')
      await click('[data-testid="dapp-open-batch"]')
    },
  },
  {
    id: 'typed',
    label: 'A site asks to sign typed data (EIP-712)',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_signTypedData_v4', [SAFE, JSON.stringify(MAIL)]),
  },
  {
    id: 'typed-named',
    label: 'A site asks the renamed team Safe to sign typed data: “Sign as” its name',
    route: '/',
    seed: namedWithSite,
    then: ask(SITE, 'eth_signTypedData_v4', [SAFE, JSON.stringify(MAIL)]),
  },
  {
    id: 'approve',
    label: 'A site asks to approve unlimited USDC',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_sendTransaction', [{ from: SAFE, to: USDC, data: encodeFunctionData({ abi: parseAbi(['function approve(address spender, uint256 amount) returns (bool)']), functionName: 'approve', args: [PAYEE, maxUint256] }) }]),
  },
  {
    id: 'unwrap',
    label: 'A site asks to unwrap 0.01 WETH: the description that comes with Winterlock, the token’s contract a link to the explorer',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_sendTransaction', [{ from: SAFE, to: WETH, data: encodeFunctionData({ abi: parseAbi(['function withdraw(uint256 wad)']), functionName: 'withdraw', args: [parseEther('0.01')] }) }]),
  },
  {
    id: 'permit',
    label: 'A site asks to sign a permit: 5,000 USDC, more than the Safe holds',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_signTypedData_v4', [SAFE, JSON.stringify(PERMIT)]),
  },
  {
    id: 'refused',
    label: 'A site’s request refused: a call to the Safe itself',
    route: '/',
    seed: withSite,
    then: ask(SITE, 'eth_sendTransaction', [{ from: SAFE, to: SAFE, data: encodeFunctionData({ abi: parseAbi(['function enableModule(address module)']), functionName: 'enableModule', args: [PAYEE] }) }]),
  },
  { id: 'site-low-eth', label: `A site’s transaction refused on your wallet’s Home, over it from the screen bar’s row, Home dimmed under the account menu’s scrim (screens/flat-sites.tsx; Q323), as the refused bar says one (dapp-refused.tsx): “Winterlock refused a site’s request without asking you”, “https://app.example.org asked your Winterlock Wallet for a transaction. Nothing was signed.”, then “Why it was refused” open: “${lowEth(LOW_ETH_SAMPLE.balance, LOW_ETH_SAMPLE.value, LOW_ETH_SAMPLE.fee).review}”, and Dismiss; the site hears its first sentence alone`, route: '/', seed: lowEthAsk },
  { id: 'flat-site-connect', label: 'The flat wallet (local build, tester build): a site asks to connect, in our request’s look, over Home from the screen bar’s row as the account menu opens, Home dimmed under its scrim; Escape is Cancel, a tap on the dimmed Home does nothing (screens/flat-sites.tsx; Max, 19 Dec): “A site asks to connect”, app.example.org’s letter disc and host as the site bar shows them, then the bar’s first step in a ruled panel, its parts 12 px apart as the release’s: “Choose a wallet”, your Winterlock Wallet alone as its row; Next and Cancel, greyed for a moment as the request appeared by itself', route: '/', seed: flatAsk('connect') },
  { id: 'flat-site-connect-gets', label: 'The flat wallet’s connect request, 2: the network skipped, as the wallet is on one; “What the site gets”, your Winterlock Wallet on its network, “Sees this account’s address and balances. Asks you before anything is signed or sent.”, then Connect, Back and Cancel', route: '/', seed: flatAsk('connect'), then: guardedTap('site-bar-next') },
  { id: 'flat-site-tx', label: 'The flat wallet: the tester page’s Swap as a site asks for it, in our request’s look, over Home from the screen bar’s row, scrolling inside its sheet: “A site asks for a transaction”, the site’s head, “From your wallet”, the call on the dusk band (Uniswap’s exactInputSingle with 0.01 ETH); no estimate, as the sample chain has no wallet created to run it on (flat-site-swap has one): “Could not estimate balance changes.”, how the call reads open under it, the most the fee takes, and Details folded; “Hold to sign and send without an estimate” and Reject', route: '/', seed: flatAsk('tx') },
  { id: 'flat-site-swap', label: 'The same Swap with its estimate read: 0.01 ETH for about 365.3 USDC via the router on the band, the warnings under it (not decoded, first call), then Wallet, Fee and Total at most; how the call reads, the router’s full address and the rest folded in Details', route: '/', seed: flatSwap },
  { id: 'flat-site-message', label: 'The flat wallet: a site asks to sign a sign-in message, in our request’s look, over Home from the screen bar’s row: “A site asks for a signature”, the site’s head, “Sign as your wallet”, the account on its network, the message, “The site gets your wallet’s signature (EIP-1271)” folded; Sign and Reject', route: '/', seed: flatAsk('message') },
  { id: 'flat-site-connect-send', label: 'The flat wallet: a site asks to connect while Send’s list shows, over Send from the screen bar’s row as on Home, Send dimmed under it, its back control and title too; the request as on Home', route: `/safe/${CHAIN}/${WALLET}/send`, seed: flatAsk('connect') },
  { id: 'flat-site-bar', label: 'The flat wallet’s site bar on Home, app.example.org connected: our bar (screens/site-bar.tsx), its letter disc, its host, the dusk mark, then Details and Disconnect; no Connect while none is connected, as the flat wallet connects a site on its own request only', route: '/', seed: flatAsk('connected') },
  { id: 'flat-site-bar-details', label: 'The flat wallet’s site bar, Details: the account the site sees, your Winterlock Wallet on its network, a line with no chevron, as the wallet has the one account', route: '/', seed: flatAsk('connected'), then: homeTap('site-bar-expand') },
  { id: 'flat-sites', label: 'The flat wallet’s Connected sites, from the menu on Home (local build, tester build): “https://app.example.org sees your wallet” and Disconnect, which ends the connection and tells the site; no WalletConnect, as the flat wallet has none', route: `/safe/${CHAIN}/${WALLET}/sites`, seed: flatSites([SITE]) },
  { id: 'flat-sites-none', label: 'The flat wallet’s Connected sites with none connected: “None yet”, as the test networks’ build always shows it (its extension gives sites no provider)', route: `/safe/${CHAIN}/${WALLET}/sites`, seed: flatSites([]) },
  ...STRIP_STATES,
  ...PAY_TRY_STATES,
  ...SAFE_TRY_STATES,
  ...SETUP_STEP_STATES,
]

const safe = `/safe/${CHAIN}/${SAFE}`

/** The catalog's previews (catalog.tsx), with the sample data's Safe and transfer. */
export const SCREENS: [string, string][] = [
  ['Home', '/'],
  ['Team Safe', safe],
  ['Pending transactions', `${safe}/waiting`],
  ['The waiting transfer', `${safe}/tx/${WAITING_HASH}`],
  ['Receive', `${safe}/receive`],
  ['Activity', `${safe}/activity`],
  ['Signers and threshold', `${safe}/owners`],
  ['Details', `${safe}/details`],
  ['Connected sites', `${safe}/sites`],
  ['Batch', `${safe}/batch`],
  ['Winterlock Wallet', `/safe/${CHAIN}/${WALLET}`],
  ['Wallet token', `/safe/${CHAIN}/${WALLET}/token/${USDC}`],
  ['Check the Safe', `${safe}/check`],
  ['Requests from sites', '/dapp'],
  ['Settings', '/settings'],
]
