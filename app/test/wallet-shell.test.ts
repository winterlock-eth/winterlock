// The flat wallet on the test networks in our screens (screens/wallet-shell.tsx over
// screens/router.tsx): an existing wallet opens our Home with the switcher, our Receive and
// Settings, our Send on johba's payment path, our Activity over his read of it, our token page and his
// pending payment, which shows on Home's block and opens his pending screen; a new one gets johba's
// setup; the relayer is the flat wallet's, and the build's networks the wallet's one, read through
// its own RPC. Nothing here renders preact: the components are called as functions and their trees
// read.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { type VNode, h, render } from 'preact'
import { act } from 'preact/test-utils'
import { getAddress, parseEther, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'

const flatOwnerMocks = vi.hoisted(() => ({
  connectFlat: null as (() => Promise<unknown>) | null,
  resolveFlatPayment: null as ((...args: unknown[]) => Promise<unknown>) | null,
  readPendingFlat: null as ((...args: unknown[]) => Promise<unknown>) | null,
}))
/** how often Home read its Safe (lib/safe-view.ts): once as it opens, and once more with each read again */
const homeReads = vi.hoisted(() => ({ n: 0 }))
vi.mock('../src/lib/safe-view', async (orig) => {
  const mod = await orig<typeof import('../src/lib/safe-view')>()
  return {
    ...mod,
    safeView: (...args: Parameters<typeof mod.safeView>) => {
      homeReads.n++
      return mod.safeView(...args)
    },
  }
})
vi.mock('../src/lib/flat-owner', async (orig) => {
  const mod = await orig<typeof import('../src/lib/flat-owner')>()
  return {
    ...mod,
    connectFlat: (...args: Parameters<typeof mod.connectFlat>) =>
      flatOwnerMocks.connectFlat ? (flatOwnerMocks.connectFlat() as ReturnType<typeof mod.connectFlat>) : mod.connectFlat(...args),
    resolveFlatPayment: (...args: Parameters<typeof mod.resolveFlatPayment>) =>
      flatOwnerMocks.resolveFlatPayment
        ? (flatOwnerMocks.resolveFlatPayment(...args) as ReturnType<typeof mod.resolveFlatPayment>)
        : mod.resolveFlatPayment(...args),
    readPendingFlat: (...args: Parameters<typeof mod.readPendingFlat>) =>
      flatOwnerMocks.readPendingFlat ? (flatOwnerMocks.readPendingFlat(...args) as ReturnType<typeof mod.readPendingFlat>) : mod.readPendingFlat(...args),
  }
})

import { AppContext, type AppState } from '../src/app'
import { NETWORKS_STAND_IN, buildNetworks, flatNetwork, shownAs } from '../src/lib/account-networks'
import { ctxFor, rpcUrlFor } from '../src/lib/chain'
import { chainById, enabledChains } from '../src/lib/chains'
import { openDb, putSetting } from '../src/lib/db'
import { FlatWaitingError } from '../src/lib/flat-receipt'
import { HOSTED_RELAYER } from '../src/lib/flat-relay'
import { type FlatAccount, stored } from '../src/lib/flat-owner'
import { DEFAULT_RELAYER, putRelayerUrl, relayerUrl } from '../src/lib/relayer'
import { walletRoute } from '../src/lib/wallet-route'
import { NO_FILTER } from '../src/lib/activity'
import { ActivityScreen } from '../src/screens/activity'
import { hasLocalWallet } from '../src/screens/intro'
import { Receive } from '../src/screens/receive'
import { Home, route } from '../src/screens/router'
import { OwnWaitingContext, SafeScreen, TxPagesContext, notOwn, reviewPage } from '../src/screens/safe-home'
import { FlatSend, TEXTS as FLAT_SEND_TEXTS } from '../src/screens/flat-send'
import { type PendingTransfer, RECHECK_MS } from '../src/screens/wallet-send'
import { SecurityPage } from '../src/screens/security'
import { Settings } from '../src/screens/settings'
import { SafeSwitch, WaitsForYouContext } from '../src/screens/switcher'
import { FlatDetail, type ShellWallet, ShellView, WalletShell, ownWaiting, walletRoutes } from '../src/screens/wallet-shell'
import { WalletOwners } from '../src/screens/wallet-team'
import { JoinPage } from '../src/screens/join'
import { TeamSend } from '../src/screens/team-send'
import { TxScreen } from '../src/screens/transaction'
import { TokenScreen } from '../src/screens/token'
import { HeaderAlerts, HeaderExtra, HeaderSheet, Screen, SiteSlot } from '../src/ui'
import { ConnectedSiteRow, ConnectedSitesNone } from '../src/screens/dapp-ask'
import { type FlatConnection, FlatConnectedSites } from '../src/screens/flat-sites'
import { WalletContext } from '../src/wallet-context'
import { freshDb } from './flat-helpers'
import { MiniDocument, MiniNode } from './mini-dom'

const CHAIN = 11155111
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OTHER = getAddress('0x5afe00000000000000000000000000000000beef')
const TOKEN = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const HOME = `/safe/${CHAIN}/${SAFE}`
const TX_HASH = `0x${'ab'.repeat(32)}` as const
const account: FlatAccount = { owner: OWNER, safe: SAFE, nonce: 3n, balance: parseEther('0.01'), registration: '0x01' }

type El = VNode<Record<string, unknown>>
const call = (n: El) => (n.type as (p: unknown) => El)(n.props)
const child = (n: El) => n.props.children as El

/** The shell's tree for `path`: its providers' values, and the screen under them. */
function shell(path: string, wallet: Partial<ShellWallet> | null = {}, reload = () => {}) {
  const w: ShellWallet | null = wallet && { account, chain: CHAIN, send: h('main', { 'data-testid': 'johba-send' }) as VNode, siteBar: h('section', { 'data-testid': 'site-bar' }), asks: h('p', { 'data-testid': 'asks' }), sheet: h('div', { 'data-testid': 'sheet' }), ...wallet }
  const app: AppState = { env: { db: {} as IDBDatabase, core: {} as never }, safeAccount: w && { owner: w.account.owner }, reload: async () => reload() }
  const top = ShellView({ app, path, wallet: w }) as El
  const extra = child(top)
  const alerts = child(extra)
  const sheet = child(alerts)
  const site = child(sheet)
  const own = child(site)
  const waits = child(own)
  const tx = child(waits)
  return { w, top, extra, alerts, sheet, site, own, waits, tx, screen: child(tx) }
}

const TO = getAddress('0x0000000000000000000000000000000000000b0b')
/** A payment of 0.001 ETH to TO that waits at nonce 3, as readPendingFlat gives it. */
const PENDING = { safe: SAFE, cosigner: undefined, receiver: TO, to: TO, value: 10n ** 15n, nonce: 3n, hash: `0x${'ab'.repeat(32)}`, total: 1n, intent: { kind: 'eth', nonce: 3n, to: TO, value: 10n ** 15n }, original: undefined, included: undefined } as PendingTransfer

afterEach(() => {
  flatOwnerMocks.connectFlat = null
  flatOwnerMocks.resolveFlatPayment = null
  flatOwnerMocks.readPendingFlat = null
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
  NETWORKS_STAND_IN.splice(0)
})

describe('an existing wallet', () => {
  it('opens our Home under the app’s context, its owner the account, with the switcher, the site bar and the last outcome', async () => {
    const reload = vi.fn()
    const { top, extra, alerts, sheet, site, screen } = shell('/', { outcome: h('p', { 'data-testid': 'done' }) }, reload)
    expect(top.type).toBe(AppContext.Provider)
    const app = top.props.value as AppState
    expect(app.safeAccount).toEqual({ owner: OWNER })
    await app.reload()
    expect(reload).toHaveBeenCalledOnce()
    expect([extra.type, (extra.props.value as El).type]).toEqual([HeaderExtra.Provider, SafeSwitch])
    expect([alerts.type, (alerts.props.value as El).props['data-testid']]).toEqual([HeaderAlerts.Provider, 'asks'])
    // a site's request over each screen from its bar's row (flat-sites.tsx, useFlatSiteAsk)
    expect([sheet.type, (sheet.props.value as El).props['data-testid']]).toEqual([HeaderSheet.Provider, 'sheet'])
    expect(site.type).toBe(SiteSlot.Provider)
    const slot = site.props.value as { bar: El; below?: El }
    expect(slot.bar.props['data-testid']).toBe('site-bar')
    expect(child(slot.below!).props['data-testid']).toBe('done')
    expect(screen.type).toBe(Home)
  })

  it('a team Safe’s Home has the site bar but not the wallet’s last outcome; the wallet’s own Home by its route has both', () => {
    const outcome = { outcome: h('p', { 'data-testid': 'done' }) }
    const slot = (path: string) => shell(path, outcome).site.props.value as { bar: El; below?: El }
    expect(slot(`/safe/${CHAIN}/${OTHER}`).bar.props['data-testid']).toBe('site-bar')
    expect(slot(`/safe/${CHAIN}/${OTHER}`).below).toBeUndefined()
    expect(slot(`/safe/${CHAIN}/${SAFE.toLowerCase()}`).bar.props['data-testid']).toBe('site-bar')
    expect(slot(`/safe/${CHAIN}/${SAFE.toLowerCase()}`).below).toBeDefined()
  })

  it('the switcher’s count badge counts what waits for the wallet’s signer in its team Safes (wallet-team.tsx, walletWaits)', async () => {
    const { waits } = shell('/')
    expect(waits.type).toBe(WaitsForYouContext.Provider)
    // no team Safe in the list: nothing waits
    const { db } = await freshDb()
    expect(await (waits.props.value as (db: IDBDatabase) => Promise<ReadonlyMap<string, number>>)(db)).toEqual(new Map())
  })

  it('one count reader while the wallet and its network stay, its counts kept for each database; another wallet or network reads again', async () => {
    type Reader = (db: IDBDatabase) => Promise<ReadonlyMap<string, number>>
    const app: AppState = { env: { db: {} as IDBDatabase, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} }
    const w: ShellWallet = { account, chain: CHAIN, send: h('main', {}) as VNode, siteBar: null, asks: null }
    const waitsOf = (wallet: ShellWallet | null) => child(child(child(child(child(child(ShellView({ app, path: '/', wallet }) as El)))))).props.value as Reader
    const read = waitsOf(w)
    // each render, and a new read of the same wallet: the same reader
    expect(waitsOf({ ...w, account: { ...account } })).toBe(read)
    expect(waitsOf(null)).toBe(waitsOf(null))
    // the database's reads, counted: the list is read once, then kept
    const { db } = await freshDb()
    let reads = 0
    const counted = new Proxy(db, {
      get(t, p) {
        if (p === 'transaction') reads++
        const v = Reflect.get(t, p, t)
        return typeof v === 'function' ? v.bind(t) : v
      },
    })
    expect(await read(counted)).toEqual(new Map())
    const once = reads
    expect(once).toBeGreaterThan(0)
    expect(await read(counted)).toEqual(new Map())
    expect(reads).toBe(once)
    // another wallet, or this one on another network: a reader of its own, which reads the list
    for (const other of [{ ...w, account: { ...account, owner: getAddress('0x0000000000000000000000000000000000000b11'), safe: OTHER } }, { ...w, chain: 84532 }]) {
      const before = reads
      const r = waitsOf(other)
      expect(r).not.toBe(read)
      expect(await r(counted)).toEqual(new Map())
      expect(reads).toBeGreaterThan(before)
    }
  })

  it('its Safe’s Home, Details and what waits are our Safe screen', () => {
    const home = shell(HOME).screen
    expect(call(home).type).toBe(SafeScreen)
    expect(call(home).props).toMatchObject({ chain: CHAIN, safe: SAFE })
    for (const view of ['details', 'waiting'] as const) {
      const at = shell(`${HOME}/${view}`).screen
      expect([at.type, at.props.chain, at.props.safe, at.props.view]).toEqual([SafeScreen, CHAIN, SAFE, view])
    }
  })

  it('our Receive and Settings, and Settings’ Password and lock in Security’s screens', () => {
    const receive = shell(`${HOME}/receive`).screen
    expect([receive.type, receive.props.chain, receive.props.safe, receive.props.move]).toEqual([Receive, CHAIN, SAFE, false])
    expect(shell('/settings').screen.type).toBe(Settings)
    expect(shell('/settings/networks').screen.props.at).toBe('networks')
    const lock = shell('/settings/lock').screen
    expect([lock.type, lock.props.p]).toEqual([SecurityPage, ['settings', 'lock']])
  })

  it('our Activity over johba’s read, filtered as its route says, a row’s details; our token page and Send, for its own Safe', () => {
    const activity = shell(`${HOME}/activity`).screen
    expect([activity.type, activity.props.safe, activity.props.chain, activity.props.filter]).toEqual([ActivityScreen, SAFE, CHAIN, NO_FILTER])
    expect(typeof activity.props.read).toBe('function')
    // a token's Activity, as a token's page opens it, started afresh
    const usdc = shell(`${HOME}/activity/${TOKEN}`).screen
    expect(usdc.props.filter).toEqual({ chain: CHAIN, token: { chain: CHAIN, token: TOKEN } })
    expect(shell(`${HOME}/activity/native`).screen.props.filter).toEqual({ chain: CHAIN, token: { chain: CHAIN, token: null } })
    expect(usdc.key).not.toBe(activity.key)
    // the details' way back to the list a row left, no other route's
    expect([shell(`${HOME}/activity/back`).screen.props.back, activity.props.back, usdc.props.back]).toEqual([true, false, false])
    expect(shell(`${HOME}/activity/back`).screen.props.filter).toEqual(NO_FILTER)
    // a row's details, by its id as the row writes it: a payment's SafeTx hash, a transfer in's hash and log index
    const sent = shell(`${HOME}/activity/tx/${TX_HASH}`).screen
    expect([sent.type, sent.props.chain, sent.props.safe, sent.props.id]).toEqual([FlatDetail, CHAIN, SAFE, TX_HASH])
    expect(shell(`${HOME}/activity/tx/${TX_HASH}%3A7`).screen.props.id).toBe(`${TX_HASH}:7`)
    // our token page: Send on for ETH and a listed token, the foot's Activity the wallet's own, filtered to the token
    const token = shell(`${HOME}/token/${TOKEN}`).screen
    expect([token.type, token.props.chain, token.props.safe, token.props.token, token.props.on]).toEqual([TokenScreen, CHAIN, SAFE, TOKEN, undefined])
    expect([token.props.noSend, token.props.activity]).toEqual([null, undefined])
    const eth = shell(`${HOME}/token/native`).screen
    expect([eth.type, eth.props.token, eth.props.noSend, eth.props.activity]).toEqual([TokenScreen, 'native', null, undefined])
    const list = shell(`${HOME}/send`).screen
    expect([list.type, list.props.wallet, list.props.chain, list.props.rest]).toEqual([FlatSend, account, CHAIN, []])
    expect(shell(`${HOME}/send/pick/native`).screen.props.rest).toEqual(['pick', 'native'])
    // no payment waits: its screen opens Home
    expect(shell(`${HOME}/send/waiting`).screen.type).toBe(Home)
  })

  it('a token’s page keyed by its network and token, so a route to another token starts it afresh (#328); Send off where the wallet doesn’t pay the token', () => {
    const at = (path: string) => shell(path).screen
    expect(at(`${HOME}/token/${TOKEN}`).key).toBe(`${CHAIN}/${SAFE}/token/${TOKEN}`)
    expect(at(`${HOME}/token/native`).key).toBe(`${CHAIN}/${SAFE}/token/native`)
    // the same route, the same page; another token, another
    expect(at(`${HOME}/token/${TOKEN}`).key).toBe(at(`${HOME}/token/${TOKEN}`).key)
    const unlisted = getAddress('0x00000000000000000000000000000000000c0ffe')
    expect(at(`${HOME}/token/${unlisted}`).key).not.toBe(at(`${HOME}/token/${TOKEN}`).key)
    // a token the wallet doesn't list: its page, Send off with Send's own line (flat-send.tsx)
    expect(at(`${HOME}/token/${unlisted}`).props.noSend).toBe(FLAT_SEND_TEXTS.unlisted)
    expect(FLAT_SEND_TEXTS.unlisted).toBe('This wallet sends ETH and its listed tokens only.')
    // not a token: the page says so, and its Send is off by that alone
    expect(at(`${HOME}/token/0x12`).props.noSend).toBeNull()
    // a Safe of the team's: no token page in the wallet, as before
    expect(at(`/safe/${CHAIN}/${OTHER}/token/native`).type).toBe(Home)
  })

  it('a payment that waits: Home and the other routes as they are, every Send route johba’s pending screen, and Home’s block counts it', async () => {
    for (const path of ['/', HOME, `${HOME}/receive`, '/settings']) {
      const { w, screen } = shell(path, { pending: PENDING })
      expect(screen, path).not.toBe(w!.send)
    }
    for (const path of [`${HOME}/send`, `${HOME}/send/pick/native`, `${HOME}/send/waiting`]) {
      const { w, screen } = shell(path, { pending: PENDING })
      expect(screen, path).toBe(w!.send)
    }
    const { own } = shell('/', { pending: PENDING })
    expect(own.type).toBe(OwnWaitingContext.Provider)
    const read = own.props.value as (db: IDBDatabase) => Promise<unknown[]>
    expect(await read({} as IDBDatabase)).toEqual([{ chain: CHAIN, safe: SAFE, nonce: 3n, d: { kind: 'eth', to: TO, value: 10n ** 15n }, href: `${HOME}/send/waiting`, hashes: [PENDING.hash] }])
    expect(await (shell('/').own.props.value as typeof read)({} as IDBDatabase)).toEqual([])
  })

  it('a payment in a block, the Safe’s nonce past it: Send opens for the next one, its own screen still there; two saved, or a nonce not past it: the pending screen (#364)', async () => {
    const included = { transaction: TX_HASH, block: 7n, status: 'paid' as const }
    const past = { ...account, nonce: 4n }
    const at = (path: string, more: Partial<ShellWallet>) => {
      const { w, screen } = shell(path, more)
      return screen === w!.send ? 'pending' : screen.type
    }
    const one = { ...PENDING, included }
    expect(at(`${HOME}/send`, { pending: one, account: past })).toBe(FlatSend)
    expect(at(`${HOME}/send/waiting`, { pending: one, account: past })).toBe('pending')
    expect(at(`${HOME}/send`, { pending: one, account: { ...account, nonce: 3n } })).toBe('pending')
    const next = { ...PENDING, nonce: 4n, other: one }
    expect(at(`${HOME}/send`, { pending: next, account: past })).toBe('pending')
    expect(at(`${HOME}/send`, { pending: { ...next, included }, account: { ...account, nonce: 5n } })).toBe('pending')
  })

  it('a token payment that waits shows its token; a cancellation, the payment it cancels', () => {
    const usdc = { address: TOKEN, symbol: 'USDC', decimals: 6 }
    const token = { ...PENDING, to: TOKEN, value: 0n, intent: { kind: 'erc20', nonce: 3n, token: usdc, to: TO, amount: 2_000_000n } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, token)).toMatchObject({ d: { kind: 'erc20', token: TOKEN, to: TO, amount: 2_000_000n }, tokens: { [TOKEN.toLowerCase()]: { symbol: 'USDC', decimals: 6 } } })
    const cancel = { ...PENDING, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 3n }, original: { hash: PENDING.hash, to: TO, value: 10n ** 15n, intent: PENDING.intent } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, cancel)).toMatchObject({ nonce: 3n, d: { kind: 'eth', to: TO, value: 10n ** 15n } })
  })

  it('a queue’s entry for the payment that waits here, or for the one its cancellation replaces, is that payment: counted and listed once', () => {
    const CANCEL = `0x${'CD'.repeat(32)}` as const
    const cancel = { ...PENDING, hash: CANCEL, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 3n }, original: { hash: PENDING.hash, to: TO, value: 10n ** 15n, intent: PENDING.intent } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, PENDING as PendingTransfer).hashes).toEqual([PENDING.hash])
    const own = [ownWaiting({ chain: CHAIN, account }, cancel)]
    expect(own[0].hashes).toEqual([CANCEL, PENDING.hash])
    // the relayer's queue lists the payment it holds, its cancellation, and a team's transaction
    const queue = [{ hash: PENDING.hash }, { hash: CANCEL.toLowerCase() as `0x${string}` }, { hash: `0x${'ef'.repeat(32)}` as const }]
    expect(notOwn(queue, own)).toEqual([queue[2]])
    // nothing waits here, or what waits names no hash (the play page's): the queue as it is
    expect(notOwn(queue, [])).toEqual(queue)
    expect(notOwn(queue, [{ }])).toEqual(queue)
  })

  it('a site’s call that waits is the call as the decoder reads it, never a transfer of 0 ETH; a cancellation with no payment kept, a cancellation', () => {
    const data = `0x095ea7b3${TO.slice(2).toLowerCase().padStart(64, '0')}${(5n).toString(16).padStart(64, '0')}` as const
    const callIntent = { kind: 'call', nonce: 3n, to: TOKEN, value: 0n, data }
    const site = { ...PENDING, to: TOKEN, value: 0n, intent: callIntent } as PendingTransfer
    // an ERC-20 approve: the allowance it sets, as a queued one reads
    expect(ownWaiting({ chain: CHAIN, account }, site).d).toEqual({ kind: 'allowance', token: TOKEN, spender: TO, amount: 5n })
    const raw = { ...site, intent: { ...callIntent, value: 7n, data: '0xdeadbeef' } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, raw).d).toMatchObject({ kind: 'raw', to: TOKEN, value: 7n, selector: '0xdeadbeef' })
    // a cancellation of a site's call: the call it cancels
    const cancelCall = { ...PENDING, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 3n }, original: { hash: PENDING.hash, to: TOKEN, value: 0n, intent: callIntent } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, cancelCall).d.kind).toBe('allowance')
    const alone = { ...PENDING, to: SAFE, value: 0n, intent: { kind: 'cancel', nonce: 3n } } as PendingTransfer
    expect(ownWaiting({ chain: CHAIN, account }, alone)).toEqual({ chain: CHAIN, safe: SAFE, nonce: 3n, d: { kind: 'cancel' }, href: `${HOME}/send/waiting`, hashes: [PENDING.hash] })
  })

  it('Home’s Review opens one in the queue on the wallet’s network straight to its transaction; on another network, the waiting screen (Q243)', () => {
    const { tx } = shell('/')
    // the one network whose transactions' screens the wallet routes: its own
    expect([tx.type, tx.props.value]).toEqual([TxPagesContext.Provider, CHAIN])
    const queued = [{ hashOk: true, hash: TX_HASH, service: { safeTxHash: TX_HASH } }] as never
    const review = (chain: number) => reviewPage({ chain, safe: OTHER, review: chain, all: 1, own: [], queued, txPages: chain === tx.props.value })
    // the wallet's network: the transaction's screen, which the wallet routes
    expect(review(CHAIN)).toBe(`/safe/${CHAIN}/${OTHER}/tx/${TX_HASH}`)
    expect(shell(review(CHAIN)).screen.type).toBe(TxScreen)
    // another network the switcher lists: the waiting screen, never back to Home
    expect(review(84532)).toBe(`/safe/84532/${OTHER}/waiting`)
    expect(shell(review(84532)).screen.type).toBe(SafeScreen)
  })

  it('Add a Safe on the wallet’s port, and a Safe’s signers with each one’s kind (screens/wallet-team.tsx)', () => {
    for (const path of ['/join', `/join/${CHAIN}/${OTHER}`, `/join/${CHAIN}/${OTHER}/review`]) {
      const at = shell(path).screen
      expect([at.type, (at.props.port as { chain: number }).chain, at.props.owner], path).toEqual([JoinPage, CHAIN, OWNER])
    }
    const owners = shell(`/safe/${CHAIN}/${OTHER}/owners`).screen
    expect([owners.type, owners.props.chain, owners.props.safe, owners.props.wallet]).toEqual([WalletOwners, CHAIN, OTHER, account])
  })

  it('a team Safe’s queued transaction on the wallet’s network: its review (screens/transaction.tsx), with Sign and Send', () => {
    const tx = shell(`/safe/${CHAIN}/${OTHER}/tx/${TX_HASH}`).screen
    expect([tx.type, tx.props.chain, tx.props.safe, tx.props.hash, tx.key]).toEqual([TxScreen, CHAIN, OTHER, TX_HASH, `${CHAIN}/${OTHER}/${TX_HASH}`])
    expect(Object.keys(tx.props.act ?? {}).sort()).toEqual(['held', 'refusal', 'send', 'sign', 'standing'])
  })

  it('a team Safe’s Send through the team port, whether the wallet’s own payment waits or not; its Activity', () => {
    for (const pending of [undefined, PENDING]) {
      const send = shell(`/safe/${CHAIN}/${OTHER}/send`, { pending }).screen
      expect([send.type, send.props.chain, send.props.safe, send.props.wallet]).toEqual([TeamSend, CHAIN, OTHER, account])
    }
    const activity = shell(`/safe/${CHAIN}/${OTHER}/activity`).screen
    expect([activity.type, activity.props.chain, activity.props.safe]).toEqual([ActivityScreen, CHAIN, OTHER])
    const details = shell(`/safe/${CHAIN}/${OTHER}/activity/tx/${TX_HASH}`).screen
    expect([details.type, details.props.safe]).toEqual([FlatDetail, OTHER])
  })

  it('Connected sites: the sites connected to the wallet, as the site listener holds them, each with its Disconnect; from a team Safe’s home, the wallet’s Safe with its address; no WalletConnect (flat-sites.tsx)', () => {
    const disconnect = vi.fn()
    const connected: FlatConnection[] = [{ origin: 'https://try.example', chain: CHAIN, safe: SAFE, owner: OWNER, disconnect }]
    const screen = call(shell(`${HOME}/sites`, { connected }).screen)
    expect([screen.type, screen.props.title, screen.props.back, screen.props.testid]).toEqual([Screen, 'Connected sites', HOME, 'home-sites'])
    // the list alone: WalletConnect's dapps would ask the release's queue, which this wallet doesn't show
    const body = [screen.props.children].flat().filter(Boolean) as El[]
    expect(body.map((c) => [c.type, c.props.connected, c.props.here])).toEqual([[FlatConnectedSites, connected, { chain: CHAIN, safe: SAFE }]])
    // shared row: same Safe omits safe address; Disconnect calls the connection's handler
    const ownRows = [call(body[0]).props.children].flat() as El[]
    expect(ownRows).toHaveLength(1)
    expect([ownRows[0].type, ownRows[0].props.origin, ownRows[0].props.sees, ownRows[0].props.safe, ownRows[0].props.onMove]).toEqual([ConnectedSiteRow, 'https://try.example', 'your wallet', undefined, undefined])
    ;(ownRows[0].props.onDisconnect as () => void)()
    expect(disconnect).toHaveBeenCalledOnce()
    // from a team Safe's home, the same list, the Safe it opened from as `here`, so the shared row shows the wallet's Safe address
    const team = ([call(shell(`/safe/${CHAIN}/${OTHER}/sites`, { connected }).screen).props.children].flat() as El[])[0]
    expect([team.type, team.props.connected, team.props.here]).toEqual([FlatConnectedSites, connected, { chain: CHAIN, safe: OTHER }])
    const teamRows = [call(team).props.children].flat() as El[]
    expect([teamRows[0].type, teamRows[0].props.safe]).toEqual([ConnectedSiteRow, SAFE])
    // none while the listener holds none, and where nothing listens (the test networks' build)
    const none = ([call(shell(`${HOME}/sites`).screen).props.children].flat() as El[])[0]
    expect([none.type, none.props.connected]).toEqual([FlatConnectedSites, []])
    expect(child(call(none)).type).toBe(ConnectedSitesNone)
  })

  it('opens Home for another Safe’s pages and for what isn’t wired yet', () => {
    for (const path of [`/safe/84532/${OTHER}/activity`, `/safe/84532/${OTHER}/send`, `/safe/${CHAIN}/${OTHER}/send/waiting`, `/safe/84532/${SAFE}/token/native`, `/safe/84532/${OTHER}/tx/${TX_HASH}`, `${HOME}/batch`, '/words', '/dapp'])
      expect(shell(path).screen.type, path).toBe(Home)
  })

  it('the routes of the catalog alone aren’t the wallet’s', () => {
    const routes = walletRoutes({ account, chain: CHAIN, send: h('main', null) })
    expect(routes.full).toBe(false)
    expect(route(`${HOME}/check`, { owner: OWNER }, routes).type).toBe(Home)
  })
})

describe('before the wallet is read', () => {
  it('Settings opens with no account and no Safe’s slots', () => {
    const { top, alerts, sheet, site, screen } = shell('/settings', null)
    expect((top.props.value as AppState).safeAccount).toBeNull()
    expect([alerts.props.value, sheet.props.value, site.props.value]).toEqual([undefined, undefined, null])
    expect(screen.type).toBe(Settings)
  })

  it('a site’s request opens over Settings at once, as on Home, where the listener runs over the wallet shown', () => {
    const asks = h('p', { 'data-testid': 'asks' })
    const sheet = h('div', { 'data-testid': 'sheet' })
    const app: AppState = { env: { db: {} as IDBDatabase, core: {} as never }, safeAccount: null, reload: async () => {} }
    for (const path of ['/settings', '/settings/networks']) {
      const alerts = child(child(ShellView({ app, path, wallet: null, asks, sheet }) as El))
      expect(alerts.type, path).toBe(HeaderAlerts.Provider)
      expect(alerts.props.value, path).toBe(asks)
      expect(child(alerts).type, path).toBe(HeaderSheet.Provider)
      expect(child(alerts).props.value, path).toBe(sheet)
    }
    // a read wallet's own request, whatever else is given
    const top = ShellView({ app, path: HOME, wallet: { account, chain: CHAIN, send: h('main', {}) as VNode, siteBar: null, asks: h('p', { 'data-testid': 'own' }), sheet: h('div', { 'data-testid': 'own-sheet' }) }, asks, sheet }) as El
    expect((child(child(top)).props.value as El).props['data-testid']).toBe('own')
    expect((child(child(child(top))).props.value as El).props['data-testid']).toBe('own-sheet')
    // the same request as Home's (useFlatSiteAsk: over the screen from the bar's row, and under the
    // row what stays of it), given to Settings, around Security and the local wallet's other
    // screens, Home and the pending screen too (browser-wallet.tsx); none before the wallet is
    // shown. Settings' shell is its own, so the wallet's sets its network again before its screens
    // read (WalletShell, ready)
    const src = readFileSync(new URL('../src/screens/browser-wallet.tsx', import.meta.url), 'utf8')
    expect(src).toContain('const { sheet, alerts } = useFlatSiteAsk(sites, shown?.wallet)')
    expect(src).toContain('<HeaderSheet.Provider value={sheet}>{screen}</HeaderSheet.Provider>')
    expect(src).toContain('<WalletShell key="settings" path={path} wallet={null} reload={() => reload(true)} asks={alerts} sheet={sheet} />')
    expect(src).toContain('account: wallet, chain, pending, send: walletSend, asks: alerts, sheet, ended,')
    expect(src).toContain('if (pending || path === send) return withAlerts(walletSend)')
    expect(src).toContain('return withAlerts(under(')
    expect(src).not.toMatch(/<FlatSiteAsk |sites=\{/)
  })

  it('a new wallet gets johba’s setup: a fresh browser holds no wallet, and only a read wallet opens our screens', async () => {
    const { db } = await freshDb()
    expect(await hasLocalWallet(db)).toBe(false)
    await expect(stored(db)).rejects.toThrow('Create a flat wallet first.')
    const src = readFileSync(new URL('../src/screens/browser-wallet.tsx', import.meta.url), 'utf8')
    const at = (s: string) => src.indexOf(s)
    // the welcome, the network's choice and the setup's review come before, and apart from, the shell over a read wallet
    expect(at("if (view === 'welcome') return <Welcome")).toBeGreaterThan(0)
    expect(at("if (view === 'choose') return <ChooseNetwork")).toBeGreaterThan(at("if (view === 'welcome')"))
    expect(at("if (view && 'wallet' in view) {")).toBeGreaterThan(at("if (view === 'choose')"))
    // Home for the reviewed Safe under the panel while the wallet is made (screens/ready-over.tsx)
    expect(at("<WalletShell path={standIn ? '/' : path} reload")).toBeGreaterThan(at("if (view && 'wallet' in view) {"))
    expect(at('<HoldButton label="Hold to create wallet"')).toBeGreaterThan(at("<WalletShell path={standIn ? '/' : path} reload"))
    expect(src.match(/<WalletShell /g)).toHaveLength(2)
    expect(at('<WalletShell key="settings" path={path} wallet={null}')).toBeGreaterThan(0)
    expect(at('<WalletShell key="settings" path={path} wallet={null}')).toBeLessThan(at("if (view === 'welcome')"))
  })
})

describe('the routes the test networks’ wallet takes', () => {
  const testnets = { DEV: true, VITE_FLAT_NETWORKS: 'testnets' }
  const local = { DEV: true, VITE_FLAT_RPC: 'http://127.0.0.1:8545' }

  it('our screens’ routes on the test networks; the local chain’s as before', () => {
    for (const path of ['/', '/settings', '/settings/lock', '/settings/password', '/settings/networks', '/security', '/security/lock', '/security/password', '/security/change-words', '/security/devices', '/security/devices/add', '/security/devices/0', '/security/devices/15', '/security/devices/1/remove', HOME, `${HOME}/details`, `${HOME}/waiting`, `${HOME}/receive`, `${HOME}/send`, `${HOME}/send/pick/native`, `${HOME}/send/token/${TOKEN}`, `${HOME}/send/waiting`, `${HOME}/activity`, `${HOME}/activity/back`, `${HOME}/activity/native`, `${HOME}/activity/${TOKEN}`, `${HOME}/activity/tx/${TX_HASH}`, `${HOME}/activity/tx/${TX_HASH}%3A7`, `${HOME}/token/native`, `${HOME}/owners`, `${HOME}/tx/${TX_HASH}`, '/join', `/join/${CHAIN}/${SAFE}`, `/join/${CHAIN}/${SAFE}/sending`, `/join/${SAFE}`, `${HOME}/sites`, `/safe/84532/${OTHER}/sites`])
      expect(walletRoute(path, testnets, true), path).toBe('ordinary')
    for (const path of ['/security/devices/16', '/security/devices/add/remove', '/security/devices/1/removed', '/security/remove', '/join/scan', `/join/31337/${SAFE}`, `/join/${CHAIN}/${SAFE}/refused`, '/join/0xab', `/join/${SAFE}/key`, '/words', `${HOME}/tx/0xab`, `${HOME}/activity/usdc`, `${HOME}/activity/back/native`, `${HOME}/activity/native/84532`, `${HOME}/activity/tx`, `${HOME}/activity/tx/0xab`, `${HOME}/activity/tx/${TX_HASH}%3A`, `${HOME}/activity/tx/${TX_HASH}/84532`, `${HOME}/send/pick/usdc`, `${HOME}/send/waiting/0xab`, `/safe/31337/${SAFE}`, `/safe/1/${SAFE}/details`, '/settings/Networks', '/security/words24', '/security/devices/16', '/security/devices/0/x', `${HOME}/sites/x`, `/safe/1/${SAFE}/sites`])
      expect(walletRoute(path, testnets, true), path).toBeNull()
    for (const path of [`/safe/31337/${SAFE}`, `/safe/31337/${SAFE}/details`, `${HOME}/sites`, '/settings/lock', '/security/devices/16', '/security/remove'])
      expect(walletRoute(path, local, true), path).toBeNull()
    for (const path of [`/safe/31337/${SAFE}/receive`, `/safe/31337/${SAFE}/sites`, '/security', '/security/change-words', '/security/devices/1/remove']) expect(walletRoute(path, local, true), path).toBe('ordinary')
  })

  it('the welcome’s doors in both: the intros and the setups they and More options start (Q290, Q298)', () => {
    const doors = ['/setup/start/wallet', '/setup/start/safe', '/setup/start/wallet/next', '/setup/start/safe/next', '/setup/device/phone']
    for (const path of doors) {
      expect(walletRoute(path, testnets, true), path).toBe('ordinary')
      expect(walletRoute(path, local, true), path).toBe('ordinary')
      expect(walletRoute(path, testnets, false), path).toBeNull()
      expect(walletRoute(path, { ...testnets, DEV: false }, true), path).toBeNull()
    }
    for (const path of ['/setup/start/phone', '/setup/start/create/next', '/setup/start/wallet/next/x', '/setup/device', '/setup/device/board', '/setup/device/usb', '/setup/key'])
      expect(walletRoute(path, testnets, true), path).toBeNull()
  })
})

describe('the relayer the screens read', () => {
  const db = () => openDb(new IDBFactory())

  it('the flat wallet’s in a flat build: the hosted one on the test networks, or the one it names', async () => {
    vi.stubEnv('DEV', true)
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RPC', '')
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(await relayerUrl(await db())).toBe(HOSTED_RELAYER)
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8547/')
    expect(await relayerUrl(await db())).toBe('http://127.0.0.1:8547')
    // the local chain's, where it names one
    vi.stubEnv('VITE_FLAT_NETWORKS', '')
    vi.stubEnv('VITE_FLAT_RPC', 'http://127.0.0.1:8545')
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8600')
    expect(await relayerUrl(await db())).toBe('http://127.0.0.1:8600')
  })

  it('in a flat build, whatever Settings names: the build’s default where it has no flat relayer; outside one, the one Settings names, else the build’s default', async () => {
    vi.stubEnv('DEV', true)
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RPC', '')
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    const named = await db()
    await putRelayerUrl(named, 'https://relayer.example/')
    expect(await relayerUrl(named)).toBe(HOSTED_RELAYER)
    // on local Anvil
    vi.stubEnv('VITE_FLAT_NETWORKS', '')
    vi.stubEnv('VITE_FLAT_RPC', 'http://127.0.0.1:8545')
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8600')
    expect(await relayerUrl(named)).toBe('http://127.0.0.1:8600')
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    expect(await relayerUrl(named)).toBe(DEFAULT_RELAYER)
    // outside a flat build: VITE_FLAT_RELAYER alone doesn't make one
    vi.stubEnv('VITE_FLAT_RPC', '')
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8600')
    expect(await relayerUrl(named)).toBe('https://relayer.example')
    expect(await relayerUrl(await db())).toBe(DEFAULT_RELAYER)
  })
})

describe('the RPC the screens read', () => {
  it('in the test networks’ build, the build’s for each of them, whatever Settings names; elsewhere the one Settings names, else the public default', async () => {
    const { db } = await freshDb()
    await putSetting(db, 'rpc:84532', 'https://rpc.example/')
    await putSetting(db, `rpc:${CHAIN}`, 'https://rpc.example/')
    expect(await rpcUrlFor(db, 84532)).toBe('https://rpc.example/')
    vi.stubEnv('DEV', true)
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv('VITE_FLAT_RPC_84532', 'http://127.0.0.1:9545')
    vi.stubEnv(`VITE_FLAT_RPC_${CHAIN}`, '')
    expect(await rpcUrlFor(db, 84532)).toBe('http://127.0.0.1:9545')
    expect(await rpcUrlFor(db, CHAIN)).toBe(chainById(CHAIN).defaultRpc)
    // a main network isn't one of them
    await putSetting(db, 'rpc:1', 'https://rpc.example/')
    expect(await rpcUrlFor(db, 1)).toBe('https://rpc.example/')
    await putSetting(db, 'rpc:1', null)
    expect(await rpcUrlFor(db, 1)).toBe(chainById(1).defaultRpc)
  })
})

describe('the build’s networks in the wallet', () => {
  /** A node at `url` that answers eth_chainId with `chain`, counting the requests. */
  function node(chain: () => number) {
    const asked: string[] = []
    vi.stubGlobal('fetch', async (url: string, init: { body: string }) => {
      asked.push(String(url))
      const body = JSON.parse(init.body) as { id: number; method: string }
      if (body.method !== 'eth_chainId') throw new Error(`unexpected ${body.method}`)
      return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, result: toHex(chain()) }), { headers: { 'content-type': 'application/json' } })
    })
    return asked
  }

  it('are the wallet’s one network, shown as itself, read through its own RPC, until undone', async () => {
    const before = buildNetworks()
    expect(before).toEqual(enabledChains().map((c) => c.id))
    const asked = node(() => 84532)
    const undo = flatNetwork(84532, 'http://127.0.0.1:9545')
    expect([buildNetworks(), shownAs(84532)]).toEqual([[84532], 84532])
    // Base Sepolia, off in this build, read there all the same: one check of its chain id
    const { db } = await freshDb()
    const ctx = await ctxFor(db, 84532)
    expect([ctx.chain.id, ctx.rpcUrl]).toEqual([84532, 'http://127.0.0.1:9545'])
    expect(await ctxFor(db, 84532)).toBe(ctx)
    expect(asked).toEqual(['http://127.0.0.1:9545/'])
    undo()
    expect(buildNetworks()).toEqual(before)
  })

  it('refuses a node on another chain, and checks again on the next read', async () => {
    let chain = 1
    node(() => chain)
    flatNetwork(CHAIN, 'http://127.0.0.1:9545')
    const { db } = await freshDb()
    await expect(ctxFor(db, CHAIN)).rejects.toThrow('The RPC at http://127.0.0.1:9545 is chain 1, not Sepolia.')
    chain = CHAIN
    expect((await ctxFor(db, CHAIN)).chain.id).toBe(CHAIN)
  })

  it('one network at a time: another wallet’s takes its place', () => {
    flatNetwork(CHAIN, 'http://127.0.0.1:9545')
    const undo = flatNetwork(421614, 'http://127.0.0.1:9546')
    expect(buildNetworks()).toEqual([421614])
    undo()
    expect(NETWORKS_STAND_IN).toEqual([])
  })
})

describe('WalletShell auto-check for pending transfers', () => {
  async function mountShell(wallet: ShellWallet, reload = vi.fn(), path = '/') {
    const doc = new MiniDocument()
    const page = new MiniNode(null)
    vi.stubGlobal('document', doc)
    vi.stubGlobal('location', { hash: '#/' })
    vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
    vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
    vi.stubGlobal('fetch', async () => {
      throw new Error('offline')
    })
    const { db } = await freshDb()
    const root = doc.body.appendChild(doc.createElement('div'))
    const env = { db, core: {} as never }
    /** the shell over `wallet`, as the host shows it after each read of the wallet */
    const show = async (wallet: ShellWallet) => {
      await act(() =>
        render(
          h(WalletContext.Provider, { value: { env } }, h(WalletShell, { path, wallet, reload })),
          root as never,
        ),
      )
      await act(() => new Promise((r) => setTimeout(r, 20)))
    }
    await show(wallet)
    return {
      env,
      reload,
      show,
      unmount: async () => {
        await act(() => render(null, root as never))
        db.close()
      },
    }
  }

  /** Waits for what the shell does by itself, which a busy computer delays. The exact counts are
   * checked after it. */
  const until = (check: () => void) => act(() => vi.waitFor(check, { timeout: 4_000, interval: 5 }))

  it('auto-checks a pending transfer when the Safe nonce already advanced even without pending.included', async () => {
    const local = { chain: CHAIN }
    const resolve = vi.fn(async () => ({ status: 'paid', hash: PENDING.hash, safe: SAFE, nonce: '3', transaction: TX_HASH }))
    flatOwnerMocks.connectFlat = async () => local
    flatOwnerMocks.resolveFlatPayment = resolve
    const w: ShellWallet = {
      account: { ...account, nonce: 4n },
      chain: CHAIN,
      pending: { ...PENDING, nonce: 3n, included: undefined },
      send: h('main', null) as VNode,
      siteBar: null,
      asks: null,
    }
    const { env, reload, unmount } = await mountShell(w)
    try {
      await until(() => expect(reload).toHaveBeenCalled())
      expect(resolve).toHaveBeenCalledTimes(1)
      expect(resolve.mock.calls[0].slice(0, 3)).toEqual([env, local, PENDING.hash])
      expect(reload).toHaveBeenCalledOnce()
    } finally {
      await unmount()
    }
  })

  it('checks an earlier payment in a block by itself while a later one waits (#364)', async () => {
    const EARLIER = `0x${'cd'.repeat(32)}` as const
    const resolve = vi.fn(async () => ({ status: 'paid', hash: EARLIER, safe: SAFE, nonce: '3', transaction: TX_HASH }))
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.resolveFlatPayment = resolve
    const other = { ...PENDING, hash: EARLIER, included: { transaction: TX_HASH, block: 7n, status: 'paid' as const } }
    const w: ShellWallet = { account: { ...account, nonce: 4n }, chain: CHAIN, pending: { ...PENDING, nonce: 4n, other }, send: h('main', null) as VNode, siteBar: null, asks: null }
    const { reload, unmount } = await mountShell(w)
    try {
      await until(() => expect(reload).toHaveBeenCalled())
      expect(resolve.mock.calls.map((c: unknown[]) => c[2])).toEqual([EARLIER])
      expect(reload).toHaveBeenCalledOnce()
    } finally {
      await unmount()
    }
  })

  const settled = (): ShellWallet => ({
    account: { ...account, nonce: 4n },
    chain: CHAIN,
    pending: { ...PENDING, nonce: 3n, included: undefined },
    send: h('main', null) as VNode,
    siteBar: null,
    asks: null,
  })

  it('reads the wallet again where another transaction used the nonce (superseded)', async () => {
    const resolve = vi.fn(async () => ({ status: 'superseded', hash: PENDING.hash, safe: SAFE, nonce: '3', transaction: TX_HASH }))
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.resolveFlatPayment = resolve
    const { reload, unmount } = await mountShell(settled())
    try {
      await until(() => expect(reload).toHaveBeenCalled())
      expect(resolve).toHaveBeenCalledOnce()
      expect(reload).toHaveBeenCalledOnce()
    } finally {
      await unmount()
    }
  })

  it('Home reads again where the wallet as read shows that what waits changed without a check from here (a delivery recorded its own outcome)', async () => {
    const resolve = vi.fn(async () => { throw new Error('not asked') })
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.resolveFlatPayment = resolve
    // a cancellation just saved: the Safe's nonce hasn't moved and no block has it, so nothing checks it
    const waiting: ShellWallet = { account: { ...account, nonce: 3n }, chain: CHAIN, pending: { ...PENDING, nonce: 3n, included: undefined }, send: h('main', null) as VNode, siteBar: null, asks: null }
    homeReads.n = 0
    const { reload, show, unmount } = await mountShell(waiting, vi.fn(), `/safe/${CHAIN}/${SAFE}`)
    try {
      await until(() => expect(homeReads.n).toBe(1))
      // the wallet read again with the same payment waiting: Home stays as it is
      await show({ ...waiting, pending: { ...waiting.pending! } })
      await act(() => new Promise((r) => setTimeout(r, 100)))
      expect(homeReads.n).toBe(1)
      // its transaction is in a block: the Safe's nonce moved, and Home's queue is read again
      await show({ ...waiting, pending: { ...waiting.pending!, included: { transaction: TX_HASH, block: 7n, status: 'cancelled' as const } } })
      await until(() => expect(homeReads.n).toBeGreaterThanOrEqual(2))
      const inBlock = homeReads.n
      // read again without it, its outcome recorded by its own delivery: once more
      await show({ ...waiting, account: { ...account, nonce: 4n }, pending: undefined })
      await until(() => expect(homeReads.n).toBeGreaterThan(inBlock))
      // and a payment that comes to wait
      const gone = homeReads.n
      await show({ ...waiting, account: { ...account, nonce: 4n }, pending: { ...PENDING, nonce: 4n, included: undefined } })
      await until(() => expect(homeReads.n).toBeGreaterThan(gone))
    } finally {
      await unmount()
    }
    expect(reload.mock.calls.length).toBeLessThanOrEqual(1)
  })

  it('stops after six reads that failed in a row, the wallet not read again; on the pending screen it leaves the check to that screen', async () => {
    const resolve = vi.fn(async () => { throw new Error('No history.') })
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.resolveFlatPayment = resolve
    flatOwnerMocks.readPendingFlat = async () => PENDING
    const onScreen = await mountShell(settled(), vi.fn(), `/safe/${CHAIN}/${SAFE}/send`)
    await onScreen.unmount()
    expect(resolve).not.toHaveBeenCalled()
    // the waits between checks end at once, so only their number is counted
    const waits: number[] = []
    const real = globalThis.setTimeout
    vi.stubGlobal('setTimeout', (f: () => void, ms = 0, ...rest: unknown[]) => {
      if (!ms || ms % (2 * RECHECK_MS)) return real(f, ms, ...rest)
      waits.push(ms)
      return real(f, 0)
    })
    const { reload, unmount } = await mountShell(settled())
    try {
      await until(() => expect(resolve.mock.calls.length).toBeGreaterThanOrEqual(6))
      // no seventh
      await act(() => new Promise((r) => real(r, 100)))
      expect(resolve).toHaveBeenCalledTimes(6)
      expect(waits).toEqual([2, 4, 8, 16, 32].map((n) => n * RECHECK_MS))
      expect(reload).not.toHaveBeenCalled()
    } finally {
      await unmount()
    }
  })

  it('two saved, both in a block: each on a timer of its own; the first stops after six failures, the second goes on; on Send and the pending screen neither runs here (#364)', async () => {
    const [FIRST, SECOND] = [`0x${'c1'.repeat(32)}`, `0x${'c2'.repeat(32)}`] as const
    const included = { transaction: TX_HASH, block: 7n, status: 'paid' as const }
    const first = { ...PENDING, hash: FIRST, nonce: 3n, included }
    const second = { ...PENDING, hash: SECOND, nonce: 4n, included }
    const w: ShellWallet = { ...settled(), account: { ...account, nonce: 5n }, pending: { ...second, other: first } }
    const asked: string[] = []
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.readPendingFlat = async (_env: unknown, _local: unknown, hash: unknown) => (hash === FIRST ? { ...first, other: second } : { ...second, other: first })
    flatOwnerMocks.resolveFlatPayment = async (_env: unknown, _local: unknown, hash: unknown) => {
      asked.push(hash as string)
      throw hash === FIRST ? new Error('No history.') : FlatWaitingError.at(7n)
    }
    for (const rest of ['send', 'send/waiting']) {
      const there = await mountShell(w, vi.fn(), `/safe/${CHAIN}/${SAFE}/${rest}`)
      await there.unmount()
    }
    expect(asked).toEqual([])
    const real = globalThis.setTimeout
    const waits: number[] = []
    vi.stubGlobal('setTimeout', (f: () => void, ms = 0, ...rest: unknown[]) => {
      if (ms < RECHECK_MS || ms % RECHECK_MS) return real(f, ms, ...rest)
      waits.push(ms / RECHECK_MS)
      return real(f, ms / RECHECK_MS)
    })
    const { reload, unmount } = await mountShell(w)
    try {
      const of = (hash: string) => asked.filter((h) => h === hash).length
      await until(() => expect(of(FIRST) >= 6 && of(SECOND) > 6).toBe(true))
      // no seventh of the first
      await act(() => new Promise((r) => real(r, 400)))
      expect(asked.filter((h) => h === FIRST)).toHaveLength(6)
      expect(asked.filter((h) => h === SECOND).length).toBeGreaterThan(6)
      expect(waits.filter((n) => n > 1)).toEqual([2, 4, 8, 16, 32])
      expect(reload).not.toHaveBeenCalled()
    } finally {
      await unmount()
    }
  })

  it('does not auto-check when pending.included is undefined and the Safe nonce has not advanced', async () => {
    const resolve = vi.fn(async () => ({ status: 'paid', hash: PENDING.hash, safe: SAFE, nonce: '3', transaction: TX_HASH }))
    flatOwnerMocks.connectFlat = async () => ({ chain: CHAIN })
    flatOwnerMocks.resolveFlatPayment = resolve
    const w: ShellWallet = {
      account: { ...account, nonce: 3n },
      chain: CHAIN,
      pending: { ...PENDING, nonce: 3n, included: undefined },
      send: h('main', null) as VNode,
      siteBar: null,
      asks: null,
    }
    const { reload, unmount } = await mountShell(w)
    try {
      expect(resolve).not.toHaveBeenCalled()
      expect(reload).not.toHaveBeenCalled()
    } finally {
      await unmount()
    }
  })
})

