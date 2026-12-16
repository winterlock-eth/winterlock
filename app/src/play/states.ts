// The named states of the play page, and the screens to jump to. A state starts from an empty
// browser: `seed` writes its storage (the password, records, settings) and the stand-ins' data
// before the app opens at `route`; `then` runs once the app shows, for what only a click or a site
// reaches. To add one, add an entry: world.ts has the sample data and the seeds.

import { encodeFunctionData, maxUint256, parseAbi, parseEther, toHex } from 'viem'
import { putSetting } from '../lib/db'
import { noteAgain } from '../lib/again'
import { lock } from '../lib/vault'
import { UNISWAP, activeTabAt, browserAllows, siteAsks } from './chrome'
import { STAND_IN_NETWORKS } from '../lib/site-chains'
import { enqueue } from '../lib/dapp-ext'
import { addSafe, updateSafe } from '../lib/admin-join'
import { hideSafe, renameSafe } from '../lib/account-menu'
import { chooseSafe } from '../lib/current'
import { hideToken } from '../lib/hidden-tokens'
import { SLIDER_LOOK_KEY } from '../lib/send-looks'
import { SAFE_SERVICE_ID, setServiceOn } from '../lib/services'
import { WORDS } from './core'
import { ALL_SIGN_SAFE, BOB, CAROL, CHAIN, COMPANION_ADMIN, COMPANION_OWNER, FIRST_ADMIN, FROST, NOT_LISTED, OWNER, PAYEE, PHONE_KEY, SAFE, SHIB, SITE, SPAM, USDC, USDT, WAITING_HASH, WALLET, WETH, type World, book, checkStalls, companion, history, holds, longAmounts, paired, password, pricedAsMainnet, safes, settings, shibIn, site, spamTokens, usdtFromOutside, waiting, walletCreated, walletHistory, walletSwap } from './world'
// Activity's second line's end (lib/activity.ts): imported apart, to keep the lines above as they were
import { ROW_END_KEY } from '../lib/activity'
import { waitingSigned, walletCalls } from './world'
// what waits (design/components.css, 51): imported apart, as Activity's
import type { Address } from 'viem'
import { ext } from '../lib/extension'
import { WAITING_MESSAGE, watchList } from '../lib/waiting-badge'
import { moreTokens, treasuryWaiting } from './world'
// Send's second round (lib/send-looks.ts): imported apart, as Activity's
import { BOOK_CLOSE_KEY, BOOK_LOOK_KEY, type BookClose, type BookLook } from '../lib/send-looks'
import { DAVE } from './world'
// ENS names typed into Send (#258): imported apart, as Activity's
import { ENS_GATEWAYS_ID } from '../lib/services'
// all networks to see, one network to act (#195): imported apart, as Activity's
import { NETWORKS_STAND_IN, keepSafeNetworks } from '../lib/account-networks'
import { PROPOSER, holdsOn } from './world'
// Activity across networks (#195): imported apart, as the lines above
import { getAddress } from 'viem'
import { L2_TOKENS, networksHistory } from './world'
// A stablecoin's week on its token's page (Max, 15 Dec): imported apart, as the lines above
import { putRange } from '../lib/prices'
// Where waiting transactions live (Q126): imported apart, as the lines above
import { WAIT_PLACE_KEY, type WaitPlace } from '../lib/activity'
// Home's count in one chip or a chip for each (Q135): imported apart, as the lines above
import { PENDING_LOOK_KEY, type PendingLook } from '../lib/wallet-view'
// the screen bar's menu control, three drawings compared (Max's note of 16 Dec): imported apart, as the site bar's
import { MENU_ICON_KEY, type MenuIconLook } from '../ui'
// A team Safe's Activity across networks (Q130): imported apart, as the lines above
import { keccak256, parseUnits, toBytes } from 'viem'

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

/** Types `value` into the field `selector` finds, as a person does. */
async function type(selector: string, value: string) {
  const el = (await shown(selector)) as HTMLInputElement
  el.value = value
  el.dispatchEvent(new Event('input', { bubbles: true }))
}

/** The member's Safes listed, with the team Safe's two transfers waiting; Bob and Carol in the
 * address book. */
async function home(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await paired(db)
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

/** The team Safe's Home as `home` has it, the screen bar's menu control drawn as `look` (ui.tsx,
 * menuIconLook). */
const menuIconOn = (look: MenuIconLook) => async (db: IDBDatabase, w: World) => {
  await home(db, w)
  await putSetting(db, MENU_ICON_KEY, look)
}

/** Home scrolled down once eight of its tokens show, so they stand under the screen bar. */
async function scrolledDown() {
  for (let i = 0; i < 300 && document.querySelectorAll('[data-testid="token-row"]').length < 8; i++) await new Promise((r) => setTimeout(r, 50))
  scrollTo({ top: 360, behavior: 'instant' })
}

/** The count badge of what waits for your signature: the five team Safes of manySafes, the team
 * Safe's two transfers and Treasury's one waiting for you, as the background counted them; the
 * team Safe on screen, or your wallet (`wallet`). The team Safe used last, then the two others, so
 * Treasury is under "Show all". */
const badged =
  (wallet = false) =>
  async (db: IDBDatabase, w: World) => {
    await manySafes(db, w)
    const now = Date.now()
    for (const [i, s] of [SAFE, MORE_SAFES[0], MORE_SAFES[1], ALL_SIGN_SAFE].entries()) await updateSafe(db, CHAIN, s, { used: now - i * 1000 })
    await treasuryWaiting(w)
    await counted(db, w, [SAFE, ALL_SIGN_SAFE])
    if (wallet) await chooseSafe(db, CHAIN, WALLET)
  }

/** Nothing waits: the member's Safes listed, the team Safe's queue empty, as the background counted
 * it. */
async function nothingWaits(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await paired(db)
  await safes(db)
  await book(db)
  await counted(db, w, [SAFE])
}

/** The same, the team Safe given a long name in the account menu, so the bar cuts it. */
async function namedSafe(db: IDBDatabase, w: World) {
  await home(db, w)
  await renameSafe(db, CHAIN, SAFE, 'Family savings Safe for the house')
}

/** A team Safe before this browser joins it: paired, with no key tree for it here. */
async function beforeJoin(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await paired(db, false)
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

/** The new transfer's form filled in: ETH from Send's list, then 0.001 ETH to Bob. */
async function sendToBob() {
  await click('[data-testid="send-token"] a')
  await type('[data-testid="to-input"]', BOB)
  await type('[data-testid="amount-input"]', '0.001')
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
  await paired(db)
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

/** The week's wallet (pricedWeek) sent three tokens unasked that look like spam (world.ts,
 * spamTokens): FROST stays in Home's list, the three go under "Other tokens" (#171). */
async function pricedSpam(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await spamTokens(db, w)
}

/** A build of mainnets stood in (#195; lib/chain.ts, NETWORKS_STAND_IN): the play page's chain read
 * as Ethereum and priced as it is (world.ts, pricedAsMainnet), OP Mainnet and Arbitrum One each read
 * through a stand-in of its own (world.ts, standIns), wherever the app reads them (ctxFor): a token's
 * page there reads the account as on Ethereum, and Send's review acts there. */
function asMainnets(w: World) {
  pricedAsMainnet()
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: CHAIN, as: 1 }, { chain: 10, as: 10, ctx: async () => w.op.chain.ctx() }, { chain: 42161, as: 42161, ctx: async () => w.arb.chain.ctx() })
}

/** The week's wallet (pricedWeek) across a build of mainnets' three networks: 0.42 ETH, 320 USDC,
 * 0.05 WETH and 1,500 FROST on Ethereum, 0.12 ETH and 0.8 WETH on OP Mainnet, 0.25 ETH and 1,000 USDC on
 * Arbitrum One. */
async function networksWallet(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  asMainnets(w)
  holdsOn(w, 'op', WALLET, { eth: parseEther('0.12'), weth: parseEther('0.8') })
  holdsOn(w, 'arb', WALLET, { eth: parseEther('0.25'), usdc: 1_000_000000n })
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
 * holding 0.2 ETH and 500 USDC; none on OP Mainnet. */
async function networksDiffer(db: IDBDatabase, w: World) {
  await home(db, w)
  asMainnets(w)
  w.arb.chain.addSafe({ address: SAFE, owners: [OWNER, PROPOSER.address], threshold: 1, balance: parseEther('0.2') })
  holdsOn(w, 'arb', SAFE, { usdc: 500_000000n })
}

/** The team Safe's Home across a build of mainnets (#200): the sample's on Ethereum and no Safe at
 * its address on OP Mainnet or Arbitrum One, where 250 USDC were sent to it on Arbitrum One. */
async function networksHeldApart(db: IDBDatabase, w: World) {
  await home(db, w)
  asMainnets(w)
  holdsOn(w, 'arb', SAFE, { usdc: 250_000000n })
}

/** networksDiffer, where Home read the team Safe last (lib/account-networks.ts, keepSafeNetworks):
 * standing on Ethereum and Arbitrum One, not on OP Mainnet; so Receive names the two. */
async function networksDifferKept(db: IDBDatabase, w: World) {
  await networksDiffer(db, w)
  const t = w.chain.safe(SAFE)
  await keepSafeNetworks(db, SAFE, [CHAIN, 10, 42161], [{ chain: CHAIN, threshold: t.threshold, owners: t.owners }, { chain: 42161, threshold: 1, owners: [OWNER, PROPOSER.address] }])
}

/** Send's form once it has read the balance: 0.01 typed, Dave's address in "To", and Review. */
const reviewToDave = async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="amount-input"]', '0.01')
  await type('[data-testid="to-input"]', DAVE)
  await click('[data-testid="review"]')
}

/** Send's form once it has read the balance, the team Safe's address in "To": a Safe on Ethereum
 * alone, so on another network its warning stands under the address (#201). */
const toTeamSafe = async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', SAFE)
  await shown('[data-testid="to-elsewhere"]')
}

/** The account menu across a build of mainnets (Q63): the switcher's five team Safes (manySafes);
 * Treasury read standing on Ethereum and on Arbitrum One, with the same signers, as Home keeps it
 * (lib/account-networks.ts, keepSafeNetworks); the others on Ethereum alone. */
async function networksMenu(db: IDBDatabase, w: World) {
  await manySafes(db, w)
  asMainnets(w)
  const t = w.chain.safe(ALL_SIGN_SAFE)
  await keepSafeNetworks(db, ALL_SIGN_SAFE, [CHAIN, 10, 42161], [CHAIN, 42161].map((chain) => ({ chain, threshold: t.threshold, owners: t.owners })))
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

/** Activity: the team Safe (`team`), what waits over its History: To sign, the two transfers that
 * wait for your signature, and Waiting, a site's call you signed, 1 of 2; or the Winterlock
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

/** Activity as `seed` leaves it, with the second look of a row's second line (lib/activity.ts,
 * rowEnd): today's dollar value at its end, the time after the party (Q109). */
const withValue = (seed: (db: IDBDatabase, w: World) => Promise<void>) => async (db: IDBDatabase, w: World) => {
  await seed(db, w)
  await putSetting(db, ROW_END_KEY, 'value')
}

/** Where waiting transactions live (Q126; lib/activity.ts, waitPlace): the setting at `place`, on
 * the team Safe as Activity's states have it (activityList): the two transfers that wait for your
 * signature, the site's call you signed that waits on the other signers, and its History; or, with
 * nothing waiting (`none`), its History alone. */
const waitsAt =
  (place: WaitPlace, none = false) =>
  async (db: IDBDatabase, w: World) => {
    if (none) {
      await nothingWaits(db, w)
      pricedAsMainnet()
      history(w)
    } else await activityList(true)(db, w)
    await putSetting(db, WAIT_PLACE_KEY, place)
  }

/** A picked (Q135): Home's count in `look` (lib/wallet-view.ts, pendingLook) on the team Safe as
 * waitsAt('history') has it; with `othersOnly`, nothing waits for your signature: only the site's
 * call you signed waits on the other signers, 1 of 2, the two transfers not proposed. */
const countLook =
  (look: PendingLook, othersOnly = false) =>
  async (db: IDBDatabase, w: World) => {
    if (othersOnly) {
      await nothingWaits(db, w)
      pricedAsMainnet()
      history(w)
      waitingSigned(w)
      await putSetting(db, WAIT_PLACE_KEY, 'history')
    } else await waitsAt('history')(db, w)
    await putSetting(db, PENDING_LOOK_KEY, look)
  }

/** The team Safe's Activity across a build of mainnets (Q130): standing on Ethereum and Arbitrum
 * One (networksDifferKept), its History on Ethereum (history) and 500 USDC from Carol on Arbitrum One
 * two hours ago, so the list mixes networks and every row carries its network's logo. */
async function teamOnTwo(db: IDBDatabase, w: World) {
  await networksDifferKept(db, w)
  history(w)
  const usdc = L2_TOKENS[42161].usdc
  w.arb.service.token(usdc, 'USDC', 6)
  w.arb.service.receive(SAFE, { from: CAROL, value: parseUnits('500', 6), token: usdc, hash: keccak256(toBytes('winterlock play: 500 USDC from Carol on Arbitrum One')), at: new Date(Date.now() - 2 * 3_600_000).toISOString() })
}

/** Activity across a build of mainnets' three networks (#195): the week's wallet (networksWallet),
 * its week on Ethereum (walletHistory) and what came in on OP Mainnet and Arbitrum One (world.ts,
 * networksHistory); `down`: OP Mainnet's Safe's Transaction Service doesn't answer. */
const acrossNetworks =
  (down = false) =>
  async (db: IDBDatabase, w: World) => {
    await networksWallet(db, w)
    networksHistory(w)
    if (down) w.op.service.down = true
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
export const MAINNETS = [1, 10, 42161]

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

/** Send's list: the USDT's row, once the list offers it, then 100 in the amount. */
async function sendUsdt() {
  await click(`[data-testid="send-token"][data-token="${USDT}"] a`)
  await type('[data-testid="amount-input"]', '100')
}

/** Send's form (lib/send-looks.ts): the week's wallet (pricedWeek), the share slider in `slider`
 * ('all': the three, one under the other; 'quiet-half', D to G). */
const sendLooksSeed = (slider: string) => async (db: IDBDatabase, w: World) => {
  await pricedWeek(db, w)
  await putSetting(db, SLIDER_LOOK_KEY, slider)
}

/** Send's form with slider G's four lines compared (lib/send-looks.ts, 'lines'), the week's wallet
 * holding 12,345.67 USDC in place of its 320, so the balance shows in short ("12.34K"). */
async function linesBigUsdc(db: IDBDatabase, w: World) {
  await sendLooksSeed('lines')(db, w)
  holds(w, WALLET, { usdc: 12_345_670000n })
}

/** The week's wallet with the team Safe joined beside it, named "Treasury": an account of the
 * person's own for Send's address book. */
async function weekWithTreasury(db: IDBDatabase, w: World) {
  await pricedWeek(db, w)
  await addSafe(db, CHAIN, SAFE)
  await renameSafe(db, CHAIN, SAFE, 'Treasury')
}

/** The week's wallet with Treasury (weekWithTreasury), Send's address book in `look`, its close
 * button at `close` where given. */
const sendBookSeed = (look: BookLook, close?: BookClose) => async (db: IDBDatabase, w: World) => {
  await weekWithTreasury(db, w)
  await putSetting(db, BOOK_LOOK_KEY, look)
  if (close) await putSetting(db, BOOK_CLOSE_KEY, close)
}

/** Send's form once it has read the balance: Dave's address in "To", which neither the person's
 * accounts nor the address book know; then, as far as `step` goes, the hint tapped and "Dave"
 * typed as its name, and that saved. */
const toDave = (step: 'hint' | 'naming' | 'saved') => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', DAVE)
  if (step === 'hint') return
  await click('[data-testid="to-book-hint"]')
  await type('[data-testid="to-book-name"]', 'Dave')
  if (step === 'saved') await click('[data-testid="to-book-save"]:not([disabled])')
}

/** Send's form on the week's wallet, the play page's chain standing in for `as` (lib/chain.ts,
 * NETWORKS_STAND_IN): Ethereum (1), Arbitrum One (42161) or OP Mainnet (10), as a build of mainnets
 * sends there, so the form, its review, the bar and the name's lines name the one network; with the
 * ENS gateways for offchain names switched off where `gateways` is false. */
const nameSeed =
  (as: number, gateways = true) =>
  async (db: IDBDatabase, w: World) => {
    await pricedWeek(db, w)
    NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: CHAIN, as })
    if (!gateways) await setServiceOn(db, ENS_GATEWAYS_ID, false)
  }

/** `typed` in Send's "To" once the form has read the balance; then, as far as `step` goes, the
 * lookup's answer under the field, "Add to address book" tapped (the name offered), or 0.01 ETH and
 * Review. */
const toName = (typed: string, step: 'typed' | 'answered' | 'book' | 'review' = 'answered') => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="to-input"]', typed)
  if (step === 'typed') return
  await shown('[data-testid="to-name-source"], [data-testid="to-name-state"][data-state="failed"]')
  if (step === 'book') await click('[data-testid="to-book-hint"]')
  if (step !== 'review') return
  await type('[data-testid="amount-input"]', '0.01')
  await click('[data-testid="review"]')
}

/** `amount` in Send's amount field, once the form has read the balance (the slider follows it). */
const amountOf = (amount: string) => async () => {
  await shown('[data-testid="send-balance"]')
  await type('[data-testid="amount-input"]', amount)
}

/** A setup under way from the welcome's "Create a new wallet": the words are made at once. */
async function newWords(db: IDBDatabase, w: World) {
  await password(db)
  // the networks' stand-in endpoints, so pairing after the word check reaches no public RPC
  await settings(db, w)
  await putSetting(db, 'adminSetup', { adminDevice: 'browser', intent: 'create' })
}

/** One of the welcome's More options chosen: the phone holds the admin key. */
async function withPhone(db: IDBDatabase) {
  await password(db)
  await putSetting(db, 'adminSetup', { adminDevice: 'phone' })
}

/** More options' companion choice (testnet builds): both keys on the offline phone. */
async function companionSetup(db: IDBDatabase) {
  await password(db)
  await putSetting(db, 'adminSetup', { adminDevice: 'phone', companion: true })
}

/** The same, the phone's setup code read for an owner with nothing set yet: the pairing comes
 * next, with the wallet's payments in the same approval. */
async function companionRead(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await putSetting(db, 'adminSetup', { adminDevice: 'phone', companion: true, firstAdmin: COMPANION_ADMIN, owner: COMPANION_OWNER, device: { publicKey: PHONE_KEY } })
}

/** A new offline phone's recovery code read for the sample owner, whose slots 1 and 2 hold keys:
 * the lost phone's slot to choose. */
async function companionRecover(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
  await putSetting(db, 'adminSetup', { adminDevice: 'phone', companion: true, recoverPhone: true, firstAdmin: FIRST_ADMIN, owner: OWNER, device: { publicKey: PHONE_KEY } })
}

/** The password set, and the stand-ins' RPC and relayer: nothing else, as before a setup. */
async function nothingSetUp(db: IDBDatabase, w: World) {
  await password(db)
  await settings(db, w)
}

/** The 12 words the member has, typed in with no address: the sample words (core.ts, WORDS),
 * whose EVM version gives the sample signer; the box that they are nowhere else ticked; sent. */
async function moveWords() {
  await type('[data-testid="admin-phrase-input"]', WORDS.join(' '))
  await click('[data-testid="admin-words-nowhere-else"]')
  await click('[data-testid="admin-phrase-submit"]:not([disabled])')
}

/** After a forgotten password's delete (screens/lock.tsx): a new password, the stand-ins' RPC and
 * relayer, the session's note of the sample signer and its key's slot 1 (lib/again.ts), and the
 * welcome's "Create a new wallet" chosen since. */
async function afterReset(db: IDBDatabase, w: World) {
  await nothingSetUp(db, w)
  await noteAgain(db, OWNER, 1)
  await putSetting(db, 'adminSetup', { adminDevice: 'browser', intent: 'create' })
}

/** The same, the session's note never read: its read waits for good. */
async function afterResetReading(db: IDBDatabase, w: World) {
  await afterReset(db, w)
  const session = (globalThis as any).chrome?.storage?.session
  if (!session) return
  const get = session.get
  session.get = (k?: string | string[] | null) => ([k].flat().some((x) => String(x).startsWith('winterlock-again:')) ? new Promise(() => {}) : get(k))
}

/** Both keys on the offline phone, the Winterlock Wallet chosen; `prepared`: its first keys
 * approved at pairing. */
const companionHome = (prepared: boolean) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await companion(db, prepared)
  await safes(db, WALLET)
  await book(db)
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
  { id: 'first-open', label: 'Welcome: three choices, nothing set up; the version in short at the foot (v0.4.0 · testnet), a tap copies the whole line', route: '/' },
  { id: 'welcome-more', label: 'Welcome: More options open in place, the admin key’s three places and the phone alone (test)', route: '/', then: () => click('[data-testid="go-setup"]') },
  { id: 'settings-first', label: 'Settings before setup, the welcome’s Settings link: networks, the relayer, outside services, this browser’s storage last; the version is in the bar’s menu', route: '/settings' },
  { id: 'intro-wallet', label: 'I have a wallet: the intro before the password, funds into the Winterlock Wallet', route: '/setup/start/wallet' },
  { id: 'intro-safe', label: 'I have a Safe: the intro before the password, your signer joins the Safe', route: '/setup/start/safe' },
  { id: 'password', label: 'Setup, step 1: choose a password', route: '/setup/start/create' },
  { id: 'words', label: 'The 12 words, to write down', route: '/setup/key', seed: newWords },
  { id: 'words-check', label: 'The backup check: each word from four', route: '/setup/key', seed: newWords, then: () => click('[data-testid="admin-words-written"]') },
  { id: 'more-options', label: 'More options: a phone, the board, both keys on the phone (testnet), this browser', route: '/setup', seed: password },
  { id: 'read-key', label: 'Setup with the phone: read its setup code', route: '/setup/key', seed: withPhone },
  { id: 'companion-key', label: 'Companion only: read the offline phone’s setup code', route: '/setup/key', seed: companionSetup },
  { id: 'companion-pair', label: 'Companion only: pair your phone and enable payments in one approval', route: '/setup/pair', seed: companionRead },
  {
    id: 'companion-pair-only',
    label: 'Companion only: pair the phone alone (team Safe or older phone)',
    route: '/setup/pair',
    seed: companionRead,
    then: () => click('[data-testid="companion-pair-separate"]'),
  },
  { id: 'companion-recover', label: 'Companion only: a lost phone replaced, its slot to choose', route: '/setup/pair', seed: companionRecover },
  { id: 'companion-wallet', label: 'Companion only: the wallet’s payments approved at pairing, not created yet', route: '/', seed: companionHome(true) },
  {
    id: 'companion-enroll',
    label: 'Companion only: the offline phone’s request over the screen',
    route: `/join/${WALLET}/${CHAIN}`,
    seed: companionHome(false),
    then: () => click('[data-testid="join-ask"]'),
  },
  {
    id: 'recovery-choices',
    label: 'Move your 12 words here, no address entered: both key versions, each with its signer and personal wallet; the EVM one’s wallet holds ETH, USDC and WETH (the sample words typed in)',
    route: '/setup/words',
    seed: nothingSetUp,
    then: moveWords,
  },
  { id: 'previous-wallet', label: 'After a reset, Create a new wallet from the welcome: Previous wallet found, recover the previous signer or set up a different wallet', route: '/setup/key', seed: afterReset },
  { id: 'previous-checking', label: 'After a reset: Checking your previous signer, held while the note of it is read', route: '/setup/key', seed: afterResetReading },
  { id: 'slots', label: 'Your signer and its three slots', route: '/owner', seed: home },
  { id: 'home', label: 'Home: a team Safe, ETH, USDC and WETH, 2 waiting', route: '/', seed: home },
  { id: 'home-named', label: 'Home: the team Safe named “Family savings Safe for the house”, “Safe: ” and its name cut in the bar', route: '/', seed: namedSafe },
  { id: 'waiting', label: 'Waiting: the team Safe’s two transfers to sign', route: `/safe/${CHAIN}/${SAFE}/waiting`, seed: home },
  { id: 'sign', label: 'Team signing: 0.25 ETH to bob.eth, Confirm pinned', route: `/safe/${CHAIN}/${SAFE}/tx/${WAITING_HASH}`, seed: home },
  { id: 'send', label: 'Send: 0.001 ETH to Bob, filled in', route: `/safe/${CHAIN}/${SAFE}/send`, seed: home, then: sendToBob },
  {
    id: 'send-review',
    label: 'Send: checked before signing, Bob’s address in full',
    route: `/safe/${CHAIN}/${SAFE}/send`,
    seed: home,
    then: async () => {
      await sendToBob()
      await click('[data-testid="review"]')
    },
  },
  { id: 'wallet', label: 'Home: Winterlock Wallet, not created yet', route: '/', seed: wallet },
  { id: 'switcher', label: 'The account menu open: your wallet, three Safes used last, Show all over two more, one hidden', route: '/', seed: manySafes, then: () => click('[data-testid="safe-switch"]') },
  { id: 'waiting-top', label: 'What waits, on top: the team Safe’s Home, “Pending transactions” right after the round actions, “2 waiting” with Review and its chevron beside it, then its five tokens, the first 28 px under the chip (Q104); the count badge 2 on Activity (to sign)', route: '/', seed: waitingHome() },
  { id: 'waiting-top-many', label: 'What waits on top, a Safe of eleven tokens: the block where it was, the eleven under it', route: '/', seed: waitingHome(true) },
  { id: 'waiting-none', label: 'Nothing waits: no block on Home, no badge on Activity, the switcher or the menu', route: '/', seed: nothingWaits },
  { id: 'waiting-badge', label: 'The count badge: on the team Safe’s Home, 2 on Activity (to sign) and 1 on the switcher after its chevron (Treasury’s, in your other accounts)', route: '/', seed: badged() },
  { id: 'waiting-badge-menu', label: 'The count badge in the account menu, from your wallet: 3 on the switcher (in your other accounts), 2 after the team Safe’s name, 1 after “Show all” and its chevron (Treasury’s, under it)', route: '/', seed: badged(true), then: () => click('[data-testid="safe-switch"]') },
  { id: 'bar-menu', label: 'The screen bar’s menu open on a team Safe’s home: This Safe (Signers and threshold, Details, Connected sites, Open in Safe’s app), then Settings, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: home, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'bar-menu-wallet', label: 'The screen bar’s menu open on your wallet’s home: This wallet (Your Winterlock signer and keys, Connected sites), then Settings, Lock now, Feedback, and the version at its foot, a tap copies it', route: '/', seed: pricedWeek, then: () => click('[data-testid="safe"] [data-testid="bar-menu-button"]') },
  { id: 'bar-menu-three', label: 'The screen bar’s menu control, three bars, as before (Max’s note of 16 Dec, “change the burger menu to two bigger vertical line instead of three small ones”, read two ways, so three drawings compared; setting bar:menuIcon, three, the look until one is chosen): the team Safe’s Home', route: '/', seed: menuIconOn('three') },
  { id: 'bar-menu-stacked', label: 'The menu control, two bigger bars one over the other, longer and a stroke heavier than the three (setting bar:menuIcon, stacked); the same 44 px target, named “Menu”', route: '/', seed: menuIconOn('stacked') },
  { id: 'bar-menu-upright', label: 'The menu control, two bigger bars side by side, upright (setting bar:menuIcon, upright); the same 44 px target, named “Menu”', route: '/', seed: menuIconOn('upright') },
  { id: 'bar-sticky', label: 'The bar stuck (Max’s note of 16 Dec, “make the top bar with the address frozen”): the team Safe of eleven tokens scrolled down, the switcher and the menu control on top, the tokens going under the bar’s own ground, no rule under it; the name and the short address a step smaller (16 and 14 px), the address’s quiet copy right after it, a tap copies it and shows the check', route: '/', seed: waitingHome(true), then: scrolledDown },
  { id: 'details', label: 'Details: the team Safe’s address, threshold and nonce, modules, guard and fallback handler, key tree', route: `/safe/${CHAIN}/${SAFE}/details`, seed: home },
  { id: 'sites', label: 'Connected sites, from the bar’s menu: the sample site connected to the team Safe', route: `/safe/${CHAIN}/${SAFE}/sites`, seed: withSite },
  { id: 'site-bar-connected', label: 'The site bar on Uniswap (app.uniswap.org), connected to your Winterlock Wallet: Uniswap’s own favicon (cdn.app.uniswap.org/favicon.png, loaded from Uniswap, never kept here) tinted in our duotone, its host and the dusk mark, then Details and Disconnect, the exit (Q110, Q111); the bar 44 px tall, as with Connect; on top, before the balance, scrolling with the screen', route: '/', seed: siteBar() },
  { id: 'site-bar-details', label: 'The site bar’s Details, over the balance: the account Uniswap sees, your Winterlock Wallet on Sepolia, a button with a chevron after the network; no Switch account', route: '/', seed: siteBar(), then: barTaps('site-bar-expand') },
  { id: 'site-bar-details-choose', label: 'Details, the account tapped: the choice of another account for Uniswap, your Winterlock Wallet or the team Safe “Treasury”', route: '/', seed: siteBar(), then: barTaps('site-bar-expand', 'site-bar-account') },
  { id: 'site-bar-other', label: 'Details of Uniswap connected to the team Safe “Treasury”: the same button, a tap chooses another account', route: '/', seed: siteBar({ to: 'treasury' }), then: barTaps('site-bar-expand') },
  { id: 'site-bar-connect', label: 'Uniswap not connected: its icon, its host and Connect, a quiet chip at the row’s end (Max: “way smaller”); the bar as tall as connected, 44 px', route: '/', seed: siteBar({ to: null }) },
  { id: 'site-bar-connect-wallet', label: 'Connect from the site bar, 1: the wallet, over the balance; your Winterlock Wallet or the team Safe “Treasury”, the one on screen chosen', route: '/', seed: siteBar({ to: null }), then: barTaps('site-bar-connect') },
  { id: 'site-bar-connect-network', label: 'Connect, 2: the network as a build of mainnets offers it, Ethereum, OP Mainnet and Arbitrum One, each with its logo; Base hidden until the wallet serves it (Q112)', route: '/', seed: siteBar({ to: null, mainnets: true }), then: barTaps('site-bar-connect', 'site-bar-next') },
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
  { id: 'networks-home', label: 'Home across a build of mainnets’ three networks (#195): your wallet on Ethereum, OP Mainnet and Arbitrum One, the dollar total over all three; each row the network’s logo on the token’s, its name in the logo’s tip and for a screen reader, never under the symbol, the symbol over its change (Max’s Q121, decided); the three logos stacked in the bar', route: '/', seed: networksWallet },
  { id: 'networks-same-token', label: 'The same token on two networks (Q62): USDC on Ethereum and USDC on Arbitrum One, two rows, each with its network’s logo on the token’s, its name in the logo’s tip', route: '/', seed: sameToken },
  { id: 'networks-acting', label: 'A screen that acts on one network: Send’s form on your wallet’s ETH on Ethereum, one logo in the bar where Home stacks three, and “On Ethereum” between the amount and “To”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: networksWallet },
  { id: 'networks-menu', label: 'The account menu across a build of mainnets (Q63): a row an address, your wallet one row with three logos, Treasury on Ethereum and Arbitrum One with two, the other Safes on Ethereum', route: '/', seed: networksMenu, then: () => click('[data-testid="safe-switch"]') },
  { id: 'networks-signers-differ', label: 'A team Safe whose signers differ between networks (Q63): 2 of 3 on Ethereum, 1 of 2 on Arbitrum One; “Signers differ between networks” under its tokens, each network’s logo, name and signers', route: '/', seed: networksDiffer },
  { id: 'networks-held-apart', label: 'Funds where a team Safe doesn’t stand (#200): the sample’s Safe on Ethereum alone, 250 USDC sent to its address on Arbitrum One; after its tokens under “Not in the balance”, out of the total, the row opening nothing, and one note: “No Safe is set up at this address on Arbitrum One, so these funds can’t be moved yet.”', route: '/', seed: networksHeldApart },
  { id: 'networks-token', label: 'A token’s page naming its network (Q112): your 0.05 WETH on Ethereum, the network’s logo and name in its facts', route: `/safe/${CHAIN}/${WALLET}/token/${WETH}`, seed: networksWallet },
  { id: 'networks-token-other', label: 'A token on another network than the one Home acts on (#195): your 1,000 USDC on Arbitrum One, from its row on Home; the page and its back step on your wallet’s Home on Ethereum, Send on and acting on Arbitrum One; the stablecoin’s price up from the band’s foot under the glow, where the blue hour’s band read as a flag (Q124), its 0.01 % steps shown and its range in the band’s tip', route: `/safe/${CHAIN}/${WALLET}/token/${L2_TOKENS[42161].usdc}/42161`, seed: networksWallet },
  { id: 'token-alpenglow', label: 'A token’s page, its band in the alpenglow’s duotone (Max’s Q124): your 0.25 ETH on Arbitrum One, its price over the range as the ridge, the lowest point on the band’s foot; no “Price as of”, each fact one line, the page whole at 320 × 600', route: `/safe/${CHAIN}/${WALLET}/token/native/42161`, seed: networksWallet },
  { id: 'networks-token-safe', label: 'The team Safe’s 500 USDC on Arbitrum One, where its signers differ (Q63): its page on the Safe’s Home on Ethereum, back to it, never to a Home on Arbitrum One where the Safe isn’t joined; Send off there, “Signing unavailable here”, as your Winterlock signer isn’t on Arbitrum One', route: `/safe/${CHAIN}/${SAFE}/token/${L2_TOKENS[42161].usdc}/42161`, seed: networksDiffer },
  { id: 'networks-send-list', label: 'Send’s list across a build of mainnets (#195): what Home lists, each row a token on a network, its network’s logo on the token’s, its name in the logo’s tip, and its value in dollars under its amount where it has a price, as Home’s rows; Ethereum first, then OP Mainnet’s ETH and WETH, Arbitrum One’s ETH and USDC; a row opens the form on its network', route: `/safe/${CHAIN}/${WALLET}/send`, seed: networksWallet },
  { id: 'networks-send-form', label: 'Send’s form on USDC from its Arbitrum One row: “On Arbitrum One” with its logo between the amount and “To”, the bar’s one logo Arbitrum One’s, “Balance: 1,000 USDC”; back to Send’s list on Ethereum; Review reads Arbitrum One through its stand-in (networks-send-review-other)', route: `/safe/42161/${WALLET}/send/pick/${L2_TOKENS[42161].usdc}/home/${CHAIN}`, seed: networksWallet },
  { id: 'networks-send-review', label: 'Send’s review naming its network (#195): 0.01 ETH to Dave “on Ethereum”, the network’s logo and name in the sentence after the address', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: networksWallet, then: reviewToDave },
  { id: 'networks-send-review-other', label: 'Send’s review on Arbitrum One (#195): 0.01 USDC to Dave “on Arbitrum One”, read through its stand-in; your wallet isn’t on Arbitrum One yet, so the relayer creates it first, “Create it, then quote”', route: `/safe/42161/${WALLET}/send/pick/${L2_TOKENS[42161].usdc}/home/${CHAIN}`, seed: networksWallet, then: reviewToDave },
  { id: 'send-contract-elsewhere', label: 'Send on Arbitrum One with the team Safe’s address in “To”, a Safe on Ethereum never created on Arbitrum One: “A contract on Ethereum, but not on Arbitrum One. Funds sent may be lost.” under the address, two lines; the review shows it under the same address (#201)', route: `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`, seed: networksWallet, then: toTeamSafe },
  { id: 'networks-receive', label: 'Receive across a build of mainnets (Q64): your wallet’s address works on Ethereum, OP Mainnet and Arbitrum One, each its logo and name, then “Send only on these networks.”; it can receive on one before it exists there', route: `/safe/${CHAIN}/${WALLET}/receive`, seed: networksWallet },
  { id: 'networks-receive-safe', label: 'Receive for a team Safe (Q64): only the networks where it stands, Ethereum and Arbitrum One, never OP Mainnet, each its logo and name', route: `/safe/${CHAIN}/${SAFE}/receive`, seed: networksDifferKept },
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
    id: 'token-spam',
    label: 'A token’s page: “Visit claim-xyz.com”, a symbol the app doesn’t show, so titled “tokens”; under “Other tokens” on Home as it looks like spam, and “Show this token”',
    route: `/safe/${CHAIN}/${WALLET}/token/${SPAM.visit}`,
    seed: pricedSpam,
  },
  { id: 'send-usdt', label: 'Send, priced as on mainnet: the list offers the 250 USDT in from outside; its row opens the form, 100 USDT typed', route: `/safe/${CHAIN}/${WALLET}/send`, seed: pricedUsdt, then: sendUsdt },
  { id: 'send-list', label: 'Send’s list, from Home’s Send: what the week’s wallet holds, as Home lists it, ETH, USDC, WETH and FROST, each row opening the form on it, its value in dollars under its amount where it has a price (Q98: “$1,350.04” under 0.42 ETH, none under FROST); “Another token” for a token by its contract', route: `/safe/${CHAIN}/${WALLET}/send`, seed: pricedWeek },
  { id: 'send-amount', label: 'Send’s form on ETH: 0.21 ETH typed at the amount’s one size, 34 px, half the balance on the share slider (A, the track), “Balance: 0.42 ETH” under it, a button with no underline, ≈ $ under the amount, the $ switch, the logo beside “Amount” (D); no What, no token contract', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: amountOf('0.21') },
  { id: 'send-sliders', label: 'Send’s share slider, the three looks one under the other at 75 % of 320 USDC: A, a track with a slanted thumb; B, eight slanted bands; C, twenty # characters', route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`, seed: sendLooksSeed('all'), then: amountOf('240') },
  {
    id: 'send-usd',
    label: 'Send in dollars: the $ switch pressed, $500 typed, 0.155551 ETH under it, the balance in dollars; a tap on the switch goes back to ETH',
    route: `/safe/${CHAIN}/${WALLET}/send/pick/native`,
    seed: pricedWeek,
    then: async () => {
      await shown('[data-testid="send-balance"]')
      await click('[data-testid="unit-switch"]')
      await type('[data-testid="amount-input"]', '500')
    },
  },
  {
    id: 'send-book',
    label: 'Send’s address book (A, the box) open upward over “To”: your accounts on this network first (Treasury), then the address book’s names (Bob, Carol); a tap fills “To”; its close a cross at its top right (1 of 3), or Escape, or a tap outside',
    route: `/safe/${CHAIN}/${WALLET}/send/pick/native`,
    seed: weekWithTreasury,
    then: () => click('[data-testid="book-button"]'),
  },
  { id: 'send-sliders-half', label: 'Send’s share slider G beside the quieter three, one under the other at 75 % of 320 USDC: D, E and F, then G, no stops’ words, the slider on the left half under the amount, “≈ $239.98” and the $ switch on the right half (Max: “an option without the percentage selections”)', route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`, seed: sendLooksSeed('quiet-half'), then: amountOf('240') },
  { id: 'send-half', label: 'Send’s share slider G alone, 0.21 ETH typed: the slider on the left half under the amount, “≈ $” and the $ switch on the right half, nothing under the field; “Balance: 0.42 ETH” under the row', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half'), then: amountOf('0.21') },
  { id: 'send-line-g1', label: 'Slider G’s line, G1 (Q119): 0.21 ETH typed; “Balance: 0.42 ETH” over the line, a button that sets Max; on the line the slider, 64 px, at its start, “≈ $675.02” right after it, under the amount, and the $ switch at its end', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half-over'), then: amountOf('0.21') },
  { id: 'send-line-g2', label: 'Slider G’s line, G2 (Q119): 0.21 ETH typed; the slider, “≈ $675.02” and the $ switch on the line, “Balance: 0.42 ETH” under it', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half-under'), then: amountOf('0.21') },
  { id: 'send-line-g3', label: 'Slider G’s line, G3 (Q119), all on one line: 0.21 ETH typed; the slider, “≈ $675.02”, the $ switch and the balance after it, “0.42 ETH”, “Balance: 0.42 ETH” in its tip; 249 px of 288 at 320 px (&w=320)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half-line'), then: amountOf('0.21') },
  { id: 'send-line-b', label: 'Slider G’s line, B (Q120): 0.21 ETH typed; one line of the $ switch at its start, “≈ $675.02” right after it and “Balance: 0.42 ETH” at its end, over A’s track and its stops, the row less 72 px', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('track-line'), then: amountOf('0.21') },
  { id: 'send-line-g4', label: 'Slider G’s line, G4 (Q129), from G3: 0.21 ETH typed; the slider taking the room left, 77.5 px at 320 px, where G3’s is 64; “≈ $675.02” after it, in the room of the most it reads, “≈ $1,350.04”, so a drag never moves the slider’s end; 16 px on, “Max: 0.42”, a button that sets Max, “Balance: 0.42 ETH” in its tip; the $ switch at the line’s very end (&w=320)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half-max'), then: amountOf('0.21') },
  { id: 'send-line-g5', label: 'Slider G5 (Q133), G4 close under the amount: 0.21 ETH typed; the line pulled up under the amount’s rule, its first mark, the $ switch’s icon, 8 px under it, where G4’s stands 24 px under it, so the amount and the line read as one; the slider, “≈ $675.02”, “Max: 0.42” and the switch as on G4 (&w=320)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('half-max-tight'), then: amountOf('0.21') },
  { id: 'send-line-b-tight', label: 'Slider B close under the amount (Q133), alone: 0.21 ETH typed; the line of the $ switch, “≈ $675.02” and “Balance: 0.42 ETH” pulled up under the amount’s rule, the switch’s icon 8 px under it, where B’s stands 24 px under it; A’s track and its stops under the line (&w=320)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendLooksSeed('track-line-tight'), then: amountOf('0.21') },
  { id: 'send-lines', label: 'Slider G’s five lines one under the other at 75 % of 320 USDC: G1, the balance over the line; G2, under it; G3, on it after the switch; G4, “Max: 320” before the switch, which ends the line, the slider taking the room left; B, the switch first over A’s track', route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`, seed: sendLooksSeed('lines'), then: amountOf('240') },
  { id: 'send-lines-zero', label: 'The five lines with nothing typed and 12,345.67 USDC held: “≈ $0.00” and the $ switch always there, so nothing jumps; the balance in four digits, “Balance: 12.34K USDC” (G3: “12.34K USDC”, G4: “Max: 12.34K”), every digit in its tip', route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`, seed: linesBigUsdc },
  { id: 'send-sliders-quiet', label: 'Send’s share slider, the quieter three one under the other at 75 % of 320 USDC: D, a hairline with a thin slanted needle; E, four hairline quarters; F, the stops’ words over a hairline', route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`, seed: sendLooksSeed('quiet'), then: amountOf('240') },
  {
    id: 'send-balance-max',
    label: 'Send’s balance tapped: “Balance: 320 USDC” is a button that sets the amount to Max, all 320 USDC, the slider at Max',
    route: `/safe/${CHAIN}/${WALLET}/send/pick/${USDC}`,
    seed: pricedWeek,
    then: async () => {
      await shown('[data-testid="send-balance"]')
      await click('[data-testid="balance-max"]')
    },
  },
  { id: 'send-book-hint', label: 'Send with an address in “To” that neither your accounts nor the address book know (Dave’s): “Add to address book” under it', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: toDave('hint') },
  { id: 'send-book-naming', label: 'The hint tapped: a name field over Dave’s address, where the name will stand, “Dave” typed, Save, and the cross that cancels it (Escape too): the hint back, nothing added; the picture’s outline in line with the name field’s top and the fields’ edge above', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: toDave('naming') },
  { id: 'send-book-saved', label: 'Saved: “Dave” over the address in “To”, now in the address book', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: toDave('saved') },
  { id: 'send-book-pictures', label: 'Send’s address book, B: no button; under “To” a row of pictures, your accounts (Treasury) then the address book (Bob, Carol), each over its name; a tap fills “To”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('pictures') },
  { id: 'send-book-fold', label: 'Send’s address book, C: “Address book” under “To” as a fold, open, the book in place with no edge', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('fold'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-layer', label: 'Send’s address book, D: the button beside “To”, the book a layer, as the account menu, open upward over “To”; its close a cross at its top right, or Escape, or a tap outside', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('layer'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-close-toggle', label: 'The address book’s close, 2 of 3 (A, the box): no cross in the book; the book’s own button beside “To” turns to a cross while it is open', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('box', 'toggle'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-close-foot', label: 'The address book’s close, 3 of 3 (A, the box): a row at the book’s foot, by the field, the cross and “Close”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('box', 'foot'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-layer-toggle', label: 'The address book D, a layer, with its close in the book’s own button (2 of 3)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('layer', 'toggle'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-book-layer-foot', label: 'The address book D, a layer, with its close a row at its foot (3 of 3)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: sendBookSeed('layer', 'foot'), then: () => click('[data-testid="book-button"]') },
  { id: 'send-name-reading', label: 'Send on Arbitrum One with an ENS name typed into “To”, slow.eth, its lookup not answered yet: “Looking up slow.eth” under the field, its three dots lit in turn', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('slow.eth', 'typed') },
  { id: 'send-name-ethereum', label: 'Send on Ethereum to dave.eth: its address for Ethereum in full under the field, “dave.eth” over it, “ENS: its address for Ethereum.” under it, and “Add to address book”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('dave.eth') },
  { id: 'send-name-default', label: 'Send on Arbitrum One to dave.eth, which has no address set for Arbitrum One: its address for every network, “ENS: its address for every network.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('dave.eth') },
  { id: 'send-name-fallback', label: 'Send on Arbitrum One to bob.eth, which has only an Ethereum address, an ordinary account’s: “Bob” (the address book’s) over it, “bob.eth · Ethereum’s, not Arbitrum One’s” under it, one line (#267)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('bob.eth') },
  { id: 'send-name-known', label: 'Send on Ethereum to bob.eth, whose address the address book names: “Bob” over it, as Activity names him, and the ENS name under it, “bob.eth · its address for Ethereum”, one line', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('bob.eth') },
  { id: 'send-name-contract', label: 'Send on Arbitrum One to team.eth, whose only address is the team Safe’s on Ethereum, a contract: refused, “This name points to a contract on Ethereum, which may not be the same on Arbitrum One. Ask for their Arbitrum One address.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('team.eth') },
  { id: 'send-name-gateway', label: 'Send on Ethereum to carol.cb.id, a name kept offchain: its gateway at api.coinbase.com gives the address, Carol’s: “Carol” (the address book’s) over it, “carol.cb.id · ENS via api.coinbase.com” under it, one line', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('carol.cb.id') },
  { id: 'send-name-book', label: 'Send on Ethereum to dave.eth, “Add to address book” tapped: “dave.eth” offered as the name, and Save', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('dave.eth', 'book') },
  { id: 'send-name-review', label: 'Send on Arbitrum One, 0.01 ETH to dave.eth, reviewed: “dave.eth” over the address the lookup gave, and where it came from under the address, from its first character', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('dave.eth', 'review') },
  { id: 'send-name-invalid', label: 'Send with “bad name.eth” in “To”, which won’t normalize: “That isn’t an address or an ENS name.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('bad name.eth') },
  { id: 'send-name-none', label: 'Send with nobody.eth in “To”, no such name: “There’s no ENS name nobody.eth.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('nobody.eth') },
  { id: 'send-name-no-address', label: 'Send on OP Mainnet with empty.eth in “To”, a name with no address: “empty.eth has no address for OP Mainnet.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(10), then: toName('empty.eth') },
  { id: 'send-name-offchain', label: 'Send on Ethereum with carol.cb.id in “To” while ENS gateways for offchain names are switched off in Settings: “carol.cb.id is kept offchain, and ENS gateways are switched off in Settings.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1, false), then: toName('carol.cb.id') },
  { id: 'send-name-gateway-down', label: 'Send on Ethereum with down.cb.id in “To”, whose gateway fails: “down.cb.id’s gateway didn’t answer. Try again.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('down.cb.id') },
  { id: 'send-name-expired', label: 'Send on Ethereum with old.eth in “To”, a name whose registration expired in 2023, its old records still answering: refused, “Expired name. Ask for their address.” (#260)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(1), then: toName('old.eth') },
  { id: 'send-name-no-answer', label: 'Send with busy.eth in “To”, whose lookup Ethereum’s node refuses: “Ethereum’s node didn’t answer. Try again.”', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: nameSeed(42161), then: toName('busy.eth') },
  { id: 'send-long', label: 'Send with a long amount, 0.419999999999999999 ETH: the figure at its one size, 34 px, scrolling inside the field, its unit whole beside it (open at 320 px: #send-long&w=320)', route: `/safe/${CHAIN}/${WALLET}/send/pick/native`, seed: pricedWeek, then: amountOf('0.419999999999999999') },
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
  {
    id: 'activity-ledger',
    label: 'Activity, every row on one grid: the kind’s icon, the title and the amount on its first line; the party’s picture, its name or its short address and the time, or “1 of 2”, on its second; each in the same place on every row. The team Safe: To sign, 0.25 ETH to bob.eth and 500 USDC to Carol, its count badge after the heading; Waiting, a site’s call you signed, 1 of 2; then History: received, sent, your signer added (its picture’s # badge on the bottom-right corner; no network’s logo, as every row is on one network, Q130), a call that failed, 1,500 FROST (a letter disc); To sign in its tint, the filter’s quiet funnel at the end of its line, in “Today”’s colour',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: activityList(true),
  },
  {
    id: 'activity-ledger-history',
    label: 'Activity, A, the ledger, History alone: your Winterlock Wallet’s day, two swaps (0.05 ETH for 160.12 USDC, 41.86 USDC for 0.0278 WETH), their two logos from bottom left to top right (no network’s logo: every row is on one network, Q130), each what left after its minus where every row has its amount and “for” what came in where every row has its party, the time where every row has it; the filter’s quiet funnel at the end of “Today”’s line; a call that moved nothing, one that failed, 1,234.56 USDC and 1,234,567,890 SHIB in; at 320 px (&w=320) the SHIB’s amount in compact notation',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: activityList(false),
  },
  {
    id: 'activity-value',
    label: 'Activity on one grid, the second look to compare (Q109): today’s dollar value at the end of each row’s second line where its token has a price, the time after the party and a dot. Your Winterlock Wallet’s day as in activity-ledger-history. At 360 px every row fits; at 320 px (&w=320) a swap’s “for …” is cut',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: withValue(activityList(false)),
  },
  {
    id: 'activity-value-team',
    label: 'Activity on one grid, the second look to compare (Q109), on the team Safe: “Bob · 1 of 2” and “$803.59” in To sign, then Waiting and History. At 360 px every row fits; at 320 px (&w=320) the Waiting call’s short address and “Winterlock Wallet” are cut',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: withValue(activityList(true)),
  },
  {
    id: 'activity-sign-tint',
    label: 'Activity, To sign in its subtle amber tint, edge to edge, ending where Waiting starts (decided: the line on its left and the hairline round it are gone). The team Safe: To sign, 0.25 ETH to bob.eth and 500 USDC to Carol, its count badge after the heading, the filter’s funnel at the end of its line; Waiting, a site’s call you signed, 1 of 2; then History: received, sent, your signer added, a call that failed, 1,500 FROST (a letter disc)',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: activityList(true),
  },
  {
    id: 'pending-a-home',
    label: 'Where waiting transactions live, A (Q126): Activity is To sign over history (Q135). The team Safe’s Home: “Pending transactions”, then “2 to sign · 1 waiting” in amber and Review with its chevron on one line, 228 of 272 px at 320 px (&w=320); no badge on Activity, the block marks what waits',
    route: '/',
    seed: waitsAt('history'),
  },
  {
    id: 'pending-a-review',
    label: 'A (Q126): what Review opens, the list of what waits, as today: the two transfers that wait for your signature, 1 of 2 signatures each, and the site’s call you signed, 1 of 2, including yours',
    route: `/safe/${CHAIN}/${SAFE}/waiting`,
    seed: waitsAt('history'),
  },
  {
    id: 'pending-a-activity',
    label: 'A (Q126, Q135): Activity, To sign over History. To sign on top in its amber tint, edge to edge, its count badge after the heading and the filter’s funnel at the end of its line: 0.25 ETH to Bob and 500 USDC to Carol, 1 of 2 each; then History under its heading: received, sent, your signer added, a call that failed, 1,500 FROST in. No Waiting: the site’s call you signed, waiting on the other signers, stays on Home’s block and the waiting screen. Rows 4 px apart, none with a network’s logo, as all are on one network (Q130)',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: waitsAt('history'),
  },
  {
    id: 'pending-a-none',
    label: 'A (Q126), nothing waits: the team Safe’s Home, no block and no badge on Activity; its Activity, History alone',
    route: '/',
    seed: waitsAt('history', true),
  },
  {
    id: 'pending-a-waiting',
    label: 'A picked (Q135), nothing to sign: the team Safe’s Home, “1 waiting” in the violet pending chip (the site’s call you signed, 1 of 2), Review and its chevron after it; the chip 12 px under “Pending transactions”, where 16 stood',
    route: '/',
    seed: countLook('line', true),
  },
  {
    id: 'pending-a-chips',
    label: 'A, a chip for each count (Q135; setting home:pendingLook, chips): “2 to sign” in amber, then “1 waiting” in violet, 8 px apart, Review and its chevron 12 px after them, 260 of 272 px at 320 px (&w=320)',
    route: '/',
    seed: countLook('chips'),
  },
  {
    id: 'pending-a-chips-waiting',
    label: 'A, a chip for each, nothing to sign (Q135): “1 waiting” alone in violet, as in the line (pending-a-waiting)',
    route: '/',
    seed: countLook('chips', true),
  },
  {
    id: 'pending-b-home',
    label: 'Where waiting transactions live, B (Q126): Activity is history plus Waiting. The team Safe’s Home as A’s: “2 to sign · 1 waiting” in amber with Review and its chevron on one line (&w=320); no badge on Activity, the block marks what waits',
    route: '/',
    seed: waitsAt('waiting'),
  },
  {
    id: 'pending-b-review',
    label: 'B (Q126): what Review opens, as A’s and today’s: the two transfers that wait for your signature, 1 of 2 signatures each, and the site’s call you signed, 1 of 2, including yours',
    route: `/safe/${CHAIN}/${SAFE}/waiting`,
    seed: waitsAt('waiting'),
  },
  {
    id: 'pending-b-activity',
    label: 'B (Q126): Activity, Waiting over History: the site’s call you signed, 1 of 2, the filter’s funnel on Waiting’s line; no To sign (the two transfers that wait for you are on Home’s block); then History: received, sent, your signer added, a call that failed, 1,500 FROST in',
    route: `/safe/${CHAIN}/${SAFE}/activity`,
    seed: waitsAt('waiting'),
  },
  {
    id: 'pending-b-none',
    label: 'B (Q126), nothing waits: the team Safe’s Home, no block and no badge on Activity; its Activity, History alone, no Waiting',
    route: '/',
    seed: waitsAt('waiting', true),
  },
  {
    id: 'activity-long',
    label: 'Activity: your Winterlock Wallet’s week with long amounts in, 1,234.56 USDC from Carol an hour ago and 1,234,567,890 SHIB from an exchange two hours ago',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: pricedLong,
  },
  {
    id: 'activity-networks',
    label: 'Activity across a build of mainnets’ three networks (#195): your wallet’s week on Ethereum, 0.12 ETH and 0.8 WETH on OP Mainnet, 0.25 ETH and 1,000 USDC on Arbitrum One, one list newest first, each row its network’s logo on the art’s bottom-right corner, as the list mixes networks (Q130); at the end of “Today”’s line the filter’s quiet funnel; the three logos stacked in the bar',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
  },
  {
    id: 'activity-networks-network',
    label: 'Activity filtered by network: Arbitrum One alone, its 1,000 USDC and 0.25 ETH, no row with a network’s logo, as all are on one (Q130); the funnel at the end of “Today”’s line marked with its dot, its name and tip “Filter: Arbitrum One”; no line names the filter',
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
    label: 'Activity’s filter menu open, hanging from the funnel at the end of “Today”’s line, its end edge on the button’s: “Network”, All networks checked, Ethereum, OP Mainnet and Arbitrum One with their logos; under a rule “Token”, All tokens checked, then each token the list moved on its network, the network’s name muted after its symbol',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(),
    then: filterBy(),
  },
  {
    id: 'activity-networks-down',
    label: 'Activity across three networks with OP Mainnet’s Safe’s Transaction Service not answering: at the top “OP Mainnet: Safe’s Transaction Service didn’t answer.” with its logo and “Try again”; Ethereum’s and Arbitrum One’s rows listed',
    route: `/safe/${CHAIN}/${WALLET}/activity`,
    seed: acrossNetworks(true),
  },
  {
    id: 'activity-networks-team',
    label: 'Activity of a team Safe on two networks (Q130): To sign’s two transfers on Ethereum, then its History on Ethereum and 500 USDC from Carol on Arbitrum One two hours ago, one list; as it mixes networks, every row carries its network’s logo, your signer added too, on its picture’s top-right corner clear of the # badge: a team Safe’s signers are per network. Filtered to one network, the logos go',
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
  { id: 'owners', label: 'Signers and threshold: the team Safe’s three, each its address over what it is, one item (Q104)', route: `/safe/${CHAIN}/${SAFE}/owners`, seed: home },
  { id: 'join-first', label: 'I have a Safe: the setup’s last step, join it', route: '/join/first', seed: home },
  { id: 'safe-check', label: 'The Safe check: the team Safe named to join it, 2 of 3, not protected yet', route: `/join/${SAFE}/${CHAIN}`, seed: beforeJoin },
  { id: 'safe-check-protected', label: 'I have a Safe: the check says a Winterlock signer must sign', route: `/join/${ALL_SIGN_SAFE}/${CHAIN}`, seed: beforeJoin },
  { id: 'join-replace', label: 'Join a Safe that doesn’t list you: 2 of 2 keys, its signers asked to replace the key that has signed with your signer', route: `/join/${NOT_LISTED.keys}/${CHAIN}`, seed: beforeJoin },
  {
    id: 'join-reading',
    label: 'Join a Safe that doesn’t list you: 2 of 2 keys, the Safe check still reading its signers (it never answers here), so no ask to replace or add yet',
    route: `/join/${NOT_LISTED.keys}/${CHAIN}`,
    seed: async (db, w) => {
      await beforeJoin(db, w)
      checkStalls(w, NOT_LISTED.keys, 'stall')
    },
  },
  {
    id: 'join-check-failed',
    label: 'Join a Safe that doesn’t list you: 2 of 2 keys, the Safe check failed (the RPC refused a read), so no ask, only “Check again” above',
    route: `/join/${NOT_LISTED.keys}/${CHAIN}`,
    seed: async (db, w) => {
      await beforeJoin(db, w)
      checkStalls(w, NOT_LISTED.keys, 'refuse')
    },
  },
  { id: 'join-replace-two', label: 'Join a Safe that doesn’t list you: 2 of 3 keys, 2 to replace with Winterlock signers, one with yours', route: `/join/${NOT_LISTED.threeKeys}/${CHAIN}`, seed: beforeJoin },
  {
    id: 'join-replace-raise',
    label: 'Join a Safe that doesn’t list you: a teammate’s Winterlock signer and 2 keys, 2 of 3; replace a key with your signer, or add it and raise the threshold to 3 of 4',
    route: `/join/${NOT_LISTED.teammate}/${CHAIN}`,
    seed: beforeJoin,
  },
  { id: 'join-add', label: 'Join a Safe that doesn’t list you: protected (3 of 3, a teammate’s Winterlock signer must sign), its signers asked to add your signer', route: `/join/${NOT_LISTED.teammateAllSign}/${CHAIN}`, seed: beforeJoin },
  { id: 'join-add-cant-tell', label: 'Join a Safe that doesn’t list you: not of Safe’s official contracts, the check can’t tell, its signers asked to add your signer', route: `/join/${NOT_LISTED.unofficial}/${CHAIN}`, seed: beforeJoin },
  { id: 'join-wallet', label: 'Keys for your wallet: this browser joins the Winterlock Wallet', route: `/join/${WALLET}/${CHAIN}`, seed: wallet },
  { id: 'move-admin', label: 'Move your admin key: from the phone to new words', route: '/admin-key/move', seed: home },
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
  { id: 'site-ask-network', label: 'Uniswap’s own request, 2: the network as a build of mainnets offers it, Ethereum, OP Mainnet and Arbitrum One, each with its logo; Next, Back and Cancel', route: '/', seed: siteBar({ to: null, mainnets: true }), then: siteAsk(UNISWAP, 'site-bar-next') },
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
]

const safe = `/safe/${CHAIN}/${SAFE}`

/** The app's routes (app.tsx), with the sample data's Safe and transfer. */
export const SCREENS: [string, string][] = [
  ['Home', '/'],
  ['Your signer and keys', '/owner'],
  ['Slot 2: take its key out', '/slot/2'],
  ['Team Safe', safe],
  ['Waiting for signatures', `${safe}/waiting`],
  ['The waiting transfer', `${safe}/tx/${WAITING_HASH}`],
  ['New transfer', `${safe}/send`],
  ['Receive', `${safe}/receive`],
  ['Activity', `${safe}/activity`],
  ['Signers and threshold', `${safe}/owners`],
  ['Details', `${safe}/details`],
  ['Connected sites', `${safe}/sites`],
  ['Batch', `${safe}/batch`],
  ['Winterlock Wallet', `/safe/${CHAIN}/${WALLET}`],
  ['Join a Safe', '/join'],
  ['Requests from sites', '/dapp'],
  ['Move the admin key', '/admin-key/move'],
  ['Settings', '/settings'],
  ['Setup: more options', '/setup'],
  ['Install (iOS)', '/install'],
]
