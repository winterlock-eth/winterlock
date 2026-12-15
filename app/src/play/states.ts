// The named states of the play page, and the screens to jump to. A state starts from an empty
// browser: `seed` writes its storage (the password, records, settings) and the stand-ins' data
// before the app opens at `route`; `then` runs once the app shows, for what only a click or a site
// reaches. To add one, add an entry: world.ts has the sample data and the seeds.

import { encodeFunctionData, maxUint256, parseAbi, parseEther, toHex } from 'viem'
import { lock } from '../lib/vault'
import { siteAsks } from './chrome'
import { addSafe } from '../lib/safe-list'
import { hideSafe, renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { ALL_SIGN_SAFE, BOB, CAROL, CHAIN, FROST, NOT_LISTED, PAYEE, SAFE, SITE, USDC, USDT, WAITING_HASH, WALLET, WETH, type World, book, checkStalls, history, holds, password, pricedAsMainnet, safes, sampleAccount, settings, site, usdtFromOutside, waiting, walletCreated, walletHistory, walletSwap } from './world'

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
async function manySafes(db: IDBDatabase, w: World) {
  await home(db, w)
  await addSafe(db, CHAIN, ALL_SIGN_SAFE)
  for (const s of MORE_SAFES) await addSafe(db, CHAIN, s)
  await renameSafe(db, CHAIN, ALL_SIGN_SAFE, 'Treasury')
  await hideSafe(db, CHAIN, MORE_SAFES[2], true)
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

/** The same, with 250 USDT paid in from outside an hour ago (world.ts, usdtFromOutside): a token
 * this browser hasn't seen the wallet deal with, listed because the chain prices it. */
async function pricedUsdt(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  usdtFromOutside(w)
}

/** A site asks once the home shows (the panel listens for sites by then); its answer is logged. */
const ask = (origin: string, method: string, params: unknown[] = []) => async () => {
  await shown('[data-testid="safe"]')
  siteAsks(origin, method, params).then(
    (a) => console.info(`play: ${origin} got`, a),
    (e) => console.error('play:', e),
  )
}

export const STATES: State[] = [
  { id: 'first-open', label: 'Welcome to the local Anvil wallet', route: '/' },
  { id: 'settings-first', label: 'Settings before opening a wallet', route: '/settings' },
  { id: 'home', label: 'Home: a team Safe, ETH, USDC and WETH, 2 waiting', route: '/', seed: home },
  { id: 'home-named', label: 'Home: the team Safe named “Family savings Safe for the house”, “Safe: ” and its name cut in the bar', route: '/', seed: namedSafe },
  { id: 'waiting', label: 'Waiting: the team Safe’s two transfers to sign', route: `/safe/${CHAIN}/${SAFE}/waiting`, seed: home },
  { id: 'sign', label: 'Review the team Safe’s transfer of 0.25 ETH to bob.eth', route: `/safe/${CHAIN}/${SAFE}/tx/${WAITING_HASH}`, seed: home },
  { id: 'wallet', label: 'Home: Winterlock Wallet, not created yet', route: '/', seed: wallet },
  { id: 'switcher', label: 'The account menu open: your wallet, three Safes used last, Show all over two more, one hidden', route: '/', seed: manySafes, then: () => click('[data-testid="safe-switch"]') },
  { id: 'bar-menu', label: 'The screen bar’s menu open on a team Safe’s home: This Safe (Signers and threshold, Details, Connected sites, Open in Safe’s app), then Settings, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: home, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'bar-menu-wallet', label: 'The screen bar’s menu open on your wallet’s home: This wallet (Connected sites), then Settings, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: pricedWeek, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'details', label: 'Details: the team Safe’s address, threshold and nonce, modules, guard and fallback handler', route: `/safe/${CHAIN}/${SAFE}/details`, seed: home },
  { id: 'sites', label: 'Connected sites, from the bar’s menu: the sample site connected to the team Safe', route: `/safe/${CHAIN}/${SAFE}/sites`, seed: withSite },
  { id: 'home-empty', label: 'Home, priced as on mainnet: first open, nothing held, ETH, USDT and USDC at $0', route: '/', seed: pricedWallet(true) },
  { id: 'home-funded', label: 'Home, priced as on mainnet: funds just in, the total in dollars, its 24 hours and 30 days', route: '/', seed: pricedWallet(false) },
  { id: 'home-week', label: 'Home, priced as on mainnet: a week later, a token without a price, Activity; no tips on the balance and its change; the range in the change’s words, “24h” underlined, a click steps on to 1W, 1M, 24h', route: '/', seed: pricedWeek },
  { id: 'home-usdt', label: 'Home, priced as on mainnet: 250 USDT in from outside, never seen here, listed with its value', route: '/', seed: pricedUsdt },
  { id: 'token-usdc', label: 'A token’s page, priced as on mainnet: your 320 USDC, its price and its change, the price over the range in the blue hour, the contract and the network', route: `/safe/${CHAIN}/${WALLET}/token/${USDC}`, seed: pricedWeek },
  { id: 'token-eth', label: 'A token’s page, priced as on mainnet: your 0.42 ETH, its price over the range in the blue hour, the network’s own coin, no contract', route: `/safe/${CHAIN}/${WALLET}/token/native`, seed: pricedWeek },
  { id: 'token-unpriced', label: 'A token’s page: 1,500 FROST, a token without a price, so no chart; the contract and the network', route: `/safe/${CHAIN}/${WALLET}/token/${FROST}`, seed: pricedWeek },
  { id: 'token-usdt', label: 'Token details for the 250 USDT received from an exchange', route: `/safe/${CHAIN}/${WALLET}/token/${USDT}`, seed: pricedUsdt },
  { id: 'receive', label: 'Receive: the Winterlock Wallet’s address', route: `/safe/${CHAIN}/${WALLET}/receive`, seed: wallet },
  { id: 'move-in', label: 'I have a wallet: move your funds in', route: `/safe/${CHAIN}/${WALLET}/receive/move`, seed: wallet },
  {
    id: 'activity',
    label: 'Activity: the team Safe’s history, by name: 0.5 ETH from Carol and 200 USDC to Bob (your address book), 0.2 ETH from your Winterlock Wallet, 1,500 FROST from dave.eth (ENS; the token’s details from the chain), your signer added, a site’s call that failed',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: async (db, w) => {
      await home(db, w)
      history(w)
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
    label: 'Locked: the password asked again',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db)
    },
  },
  {
    id: 'locked-idle',
    label: 'Locked after you were away: the auto-lock',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db, 'idle')
    },
  },
  {
    id: 'locked-restart',
    label: 'Locked after the browser restarted: no reason kept',
    route: '/',
    seed: async (db, w) => {
      await home(db, w)
      await lock(db)
      // the browser session ended: storage.session is empty, so the lock has no reason
      await (globalThis as any).chrome.storage.session.remove(null)
    },
  },
  { id: 'settings', label: 'Settings, unlocked: networks, the relayer, outside services, this browser’s storage last; the version is in the bar’s menu', route: '/settings', seed: home },
  { id: 'site-connect', label: 'A site asks to connect', route: '/', seed: home, then: ask(SITE, 'eth_requestAccounts') },
  { id: 'site-connect-wallet', label: 'A site asks to connect: your wallet alone, nothing to choose', route: '/', seed: walletAlone, then: ask(SITE, 'eth_requestAccounts') },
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
]

const safe = `/safe/${CHAIN}/${SAFE}`

/** The catalog's previews (catalog.tsx), with the sample data's Safe and transfer. */
export const SCREENS: [string, string][] = [
  ['Home', '/'],
  ['Team Safe', safe],
  ['Waiting for signatures', `${safe}/waiting`],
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
