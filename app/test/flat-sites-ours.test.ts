// The flat wallet's sites in our design (screens/flat-sites.tsx): the site bar is our bar
// (site-bar.tsx, SiteBarView) with Details and Disconnect and no Connect, its one account a line with
// no choice of another; a site's request is our request inline: the title, the site as the bar shows
// it (SiteHead), then the bar's steps to connect (FlowPanel), a message to sign, or a transaction
// being checked; a refused transaction is the refused bar's note (dapp-refused.tsx, RefusedNote)
// with its reason open; Connected sites is the release's list's rows and words, each site with its
// Disconnect. The wallet's own approve and reject stay underneath. Rendered into a small DOM
// (test/mini-dom.ts).

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, type Hex, decodeFunctionData, encodeAbiParameters, encodeFunctionData, encodeFunctionResult, getAddress, hashMessage, pad, parseAbi, parseEther, toEventSelector, toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { PERMIT2 } from '../src/lib/approvals'
import { ETH_LOG_SIMULATE } from '../src/lib/balance-changes'
import { GUARD_MS } from '../src/lib/click-guard'
import { openDb } from '../src/lib/db'
import { typedMessage } from '../src/lib/dapp-message'
import type { FlatAsk, SiteTx } from '../src/lib/flat-dapps'
import { flatTokens, readFlatHoldings } from '../src/lib/flat-home'
import { LOCAL_TEST_TOKEN as TST } from '../src/lib/flat-tokens'
import { seenTokens } from '../src/lib/held-tokens'
import { ERC20_ABI, MAX_UINT256, batchTx, safeTx } from '../src/lib/safe'
import { soloSafe } from '../src/lib/solo'
import { ConnectedSiteRow, ConnectedSitesNone } from '../src/screens/dapp-ask'
import { FlatReader } from '../src/screens/flat-site-review'
import { FlatConnectedSites, FlatSiteAsk, FlatSiteBar, isFullSiteAsk } from '../src/screens/flat-sites'
import { Addr, HOLD_MS } from '../src/ui'
import { WalletContext } from '../src/wallet-context'
import { ChainStandIn, revert } from './chain-stand-in'
import { DomEvent, MiniDocument, MiniElement, MiniNode } from './mini-dom'

const OWNER = getAddress('0x1000000000000000000000000000000000000001')
const SAFE = soloSafe(OWNER)
const SITE = 'https://app.example.org'
const WALLET = { owner: OWNER, safe: SAFE, nonce: 0n, balance: 10n ** 17n, registration: '0x' as const }

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  vi.stubGlobal('getComputedStyle', () => ({ columnGap: '0', lineHeight: '20', position: 'static' }))
  vi.stubGlobal('fetch', async () => {
    throw new Error('offline')
  })
  Object.assign(doc, { getElementById: () => null })
  Object.assign(MiniElement.prototype, { scrollIntoView() {}, getBoundingClientRect: () => ({ width: 0, height: 0 }) })
  // the request's guard reads a button's data-testid (dapp-ask.tsx, AskGuard)
  Object.defineProperty(MiniElement.prototype, 'dataset', {
    configurable: true,
    get(this: MiniElement) {
      return { testid: this.getAttribute('data-testid') ?? undefined }
    },
  })
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

async function show(node: ReturnType<typeof h<any>>, db?: IDBDatabase) {
  db ??= await openDb(new IDBFactory())
  root = doc.body.appendChild(doc.createElement('div'))
  await act(() => render(h(WalletContext.Provider, { value: { env: { db, core: {} as never } } }, node), root as never))
  return db
}
const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
const all = (id: string) => root.querySelectorAll(`[data-testid="${id}"]`)
const tap = (id: string) => act(() => (q(id) as MiniElement).click())
const hold = async (id: string) => {
  await act(() => void (q(id) as MiniElement).dispatchEvent(new DomEvent('pointerdown', { bubbles: true })))
  await act(() => new Promise((r) => setTimeout(r, HOLD_MS + 50)))
}

function ask(o: Partial<FlatAsk>): FlatAsk & { approved: number; rejected: number } {
  const a = { id: 1, origin: SITE, chain: 31337, approved: 0, rejected: 0, approve: async () => void a.approved++, reject: () => void a.rejected++, ...o }
  return a
}

describe('the flat wallet’s site bar', () => {
  it('is our bar for the page connected, with Details and Disconnect and no Connect; nothing while none is', async () => {
    let off = 0
    // the local build's Safe, whose address isn't the one the owner's derives (lib/solo.ts): still your wallet
    const safe = getAddress('0x2688915505ae150620402a829a1287e519cd12bd')
    await show(h(FlatSiteBar, { connection: { origin: SITE, chain: 31337, safe, owner: OWNER, disconnect: () => void off++ } }))
    expect(q('site-bar')?.getAttribute('data-connected')).toBe('yes')
    expect(q('site-bar-host')?.textContent).toBe('app.example.org')
    expect(all('site-bar-connect')).toHaveLength(0)
    await tap('site-bar-expand')
    // the one account the site sees, a line with no choice of another
    const account = q('site-bar-account')!
    expect(account.tagName.toLowerCase()).toBe('p')
    expect(account.textContent).toContain('Winterlock Wallet')
    expect(account.textContent).toContain('Local Anvil · chain 31337')
    await tap('site-bar-disconnect')
    expect(off).toBe(1)
    await act(() => render(null, root as never))
    await show(h(FlatSiteBar, { connection: undefined }))
    expect(q('site-bar')).toBeNull()
  })
})

describe('the flat wallet’s Connected sites', () => {
  it('each site connected, “<origin> sees your wallet” and its Disconnect, as the release’s list says it; from another Safe’s home, the wallet’s address after; “None yet” while none is', async () => {
    const off: string[] = []
    const site = (origin: string) => ({ origin, chain: 31337, safe: SAFE, owner: OWNER, disconnect: () => void off.push(origin) })
    const connected = [site(SITE), site('http://127.0.0.1:5300')]
    await show(h(FlatConnectedSites, { connected, here: { chain: 31337, safe: SAFE } }))
    const rows = all('dapp-site')
    expect(rows.map((r) => r.getAttribute('data-origin'))).toEqual([SITE, 'http://127.0.0.1:5300'])
    expect(rows.map((r) => r.getAttribute('class'))).toEqual(['t-small row', 't-small row'])
    expect(rows.map((r) => r.textContent)).toEqual([`${SITE} sees your wallet Disconnect`, 'http://127.0.0.1:5300 sees your wallet Disconnect'])
    expect(all('dapp-move')).toHaveLength(0)
    await act(() => (rows[1].querySelector('[data-testid="dapp-disconnect"]') as MiniElement).click())
    expect(off).toEqual(['http://127.0.0.1:5300'])
    expect(q('dapp-sites-none')).toBeNull()
    await act(() => render(null, root as never))
    // from a team Safe's home: the wallet's Safe, its short address after "your wallet"
    const shortSafe = `${SAFE.slice(0, 8)}…${SAFE.slice(-6)}`
    await show(h(FlatConnectedSites, { connected: [site(SITE)], here: { chain: 31337, safe: getAddress('0x5afe00000000000000000000000000000000beef') } }))
    expect(q('dapp-site')?.textContent).toBe(`${SITE} sees your wallet ${shortSafe} Disconnect`)
    expect(all('dapp-move')).toHaveLength(0)
    await act(() => render(null, root as never))
    // from the same Safe address on another chain: short address still shown
    await show(h(FlatConnectedSites, { connected: [site(SITE)], here: { chain: 11155111, safe: SAFE } }))
    expect(q('dapp-site')?.textContent).toBe(`${SITE} sees your wallet ${shortSafe} Disconnect`)
    await act(() => render(null, root as never))
    await show(h(FlatConnectedSites, { connected: [], here: { chain: 31337, safe: SAFE } }))
    expect([q('dapp-sites-none')?.textContent, q('dapp-sites-none')?.getAttribute('class'), all('dapp-site')]).toEqual(['None yet', 't-muted t-small', []])
  })

  it('shared ConnectedSiteRow and ConnectedSitesNone preserve classes, testids, optional note, ShortAddr, Use this Safe, Disconnect, and empty-state tip', async () => {
    const moved = vi.fn()
    const disconnected = vi.fn()
    const shortSafe = `${SAFE.slice(0, 8)}…${SAFE.slice(-6)}`
    await show(
      h(ConnectedSiteRow, {
        origin: SITE,
        note: h('span', { 'data-testid': 'listed-note' }, ' Listed.'),
        sees: 'Treasury',
        safe: SAFE,
        onMove: moved,
        onDisconnect: disconnected,
      }),
    )
    const row = q('dapp-site')!
    expect(row.getAttribute('class')).toBe('t-small row')
    expect(row.getAttribute('data-origin')).toBe(SITE)
    expect(q('listed-note')?.textContent).toBe(' Listed.')
    expect(row.textContent).toBe(`${SITE} Listed. sees Treasury ${shortSafe} Use this Safe Disconnect`)
    await tap('dapp-move')
    expect(moved).toHaveBeenCalledOnce()
    await tap('dapp-disconnect')
    expect(disconnected).toHaveBeenCalledOnce()

    await act(() => render(null, root as never))
    await show(h(ConnectedSitesNone, { tip: 'Connect from the site.' }))
    const empty = q('dapp-sites-none')!
    expect(empty.getAttribute('class')).toBe('t-muted t-small')
    expect(empty.querySelector('.term__label')?.textContent).toBe('None yet')
    expect(empty.querySelector('.term__tip')?.textContent).toBe('Connect from the site.')
  })
})

describe('a site’s request in the flat wallet', () => {
  it('to connect: the title, the site’s head, the bar’s steps with the wallet alone, then what the site gets and Connect', async () => {
    const a = ask({})
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET }))
    expect(q('flat-site')?.getAttribute('data-kind')).toBe('connect')
    expect(root.querySelector('.panel__title')?.textContent).toBe('A site asks to connect')
    expect(q('dapp-origin')?.getAttribute('data-origin')).toBe(SITE)
    expect(q('site-head')?.textContent).toContain('app.example.org')
    expect(q('site-bar-title')?.textContent).toBe('Choose a wallet')
    expect(all('site-bar-choice')).toHaveLength(1)
    expect(q('site-bar-choice')?.getAttribute('data-value')).toBe(SAFE)
    // the steps in a ruled panel, its parts apart, as the release's request has them (dapp-ask.tsx,
    // SiteConnectAsk; Max, 19 Dec: "give a bit more space between 'Choose a wallet', the wallet and
    // the buttons"): the title, the wallet's row and the buttons, each a part of the panel
    const steps = q('dapp-connect-steps')!
    expect([steps.tagName, steps.getAttribute('class')]).toEqual(['SECTION', 'panel'])
    expect(steps.children.map((c) => c.getAttribute('data-testid') ?? c.getAttribute('class'))).toEqual(['site-bar-title', 'site-bar-choice', 'site-bar__actions'])
    // the guard of a request that appeared by itself, as the release's (dapp-ask.tsx, AskGuard)
    expect(q('dapp-guard')?.getAttribute('data-guard')).toBe('on')
    await tap('site-bar-next')
    expect(q('site-bar-title')?.textContent).toBe('Choose a wallet')
    await act(() => new Promise((r) => setTimeout(r, GUARD_MS + 50)))
    expect(q('dapp-guard')?.getAttribute('data-guard')).toBe('off')
    await tap('site-bar-next')
    // one network: the network step is skipped
    expect(q('site-bar-title')?.textContent).toBe('What the site gets')
    await tap('site-bar-grant')
    expect(a.approved).toBe(1)
    await tap('dapp-reject')
    expect(a.rejected).toBe(1)
  })

  it('a message: plain non-spoofable title, honest meaning line, Safe address in Wallet row, SiteHead origin, hash line, Sign and Reject in the sheet’s foot', async () => {
    const hash = hashMessage('Sign in to App Example.')
    const a = ask({ message: { method: 'personal_sign', hash, body: 'Sign in to App Example.', permit: false } })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    // never spoofed by /sign in/i in arbitrary message text
    expect(root.querySelector('.tx-msg__title')?.textContent).toBe('Sign a message')
    expect(root.querySelector('.tx-msg__meaning')?.textContent).toBe('No funds move and no fee is paid.')
    expect(root.textContent).not.toContain('Proves this wallet belongs to you')
    expect(q('dapp-origin')?.getAttribute('data-origin')).toBe('https://app.example.org')
    expect(q('dapp-origin')?.querySelector('[data-testid="site-head"]')).not.toBeNull()
    expect(q('dapp-message')?.textContent).toBe('Sign in to App Example.')
    expect(q('dapp-message-hash')?.getAttribute('data-value')).toBe(hash)
    expect(root.textContent).toContain('Message hash')
    expect(root.querySelector('.tx-receipt')?.textContent).toContain(`${SAFE.slice(0, 8)}…${SAFE.slice(-6)}`)
    expect(q('dapp-signature-note')?.textContent).toContain('The site gets your wallet’s signature (EIP-1271)')
    expect(q('dapp-buttons')?.getAttribute('class')).toContain('screen-foot')
    expect(all('dapp-sign')).toHaveLength(1)
    expect(all('dapp-sign-hold')).toHaveLength(0)
    expect(q('dapp-reject')?.getAttribute('class')).toBe('btn btn--secondary')
    await act(() => new Promise((r) => setTimeout(r, GUARD_MS + 50)))
    await tap('dapp-sign')
    expect(a.approved).toBe(1)
    await tap('dapp-reject')
    expect(a.rejected).toBe(1)
  })

  it('a guarded 32-byte hash: warning without false reassuring meaning line, hash line, held to sign with Reject primary in the sheet’s foot', async () => {
    const hash = `0x${'ab'.repeat(32)}` as Hex
    const a = ask({
      message: {
        method: 'personal_sign',
        hash,
        body: hash,
        permit: false,
        view: { hex: hash },
        check: { hashLike: true },
      },
    })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    expect(root.querySelector('.tx-msg__title')?.textContent).toBe('Sign a message')
    expect(root.querySelector('.tx-msg__meaning')).toBeNull()
    expect(root.textContent).not.toContain('Proves this wallet belongs to you')
    expect(root.textContent).not.toContain('No funds move')
    expect(q('dapp-hash-like')).not.toBeNull()
    expect(q('dapp-message-hash')?.getAttribute('data-value')).toBe(hash)
    expect(q('dapp-buttons')?.getAttribute('class')).toContain('screen-foot')
    expect(q('dapp-buttons')?.getAttribute('data-hold')).toBe('hash')
    expect(all('dapp-sign')).toHaveLength(0)
    expect(all('dapp-sign-hold')).toHaveLength(1)
    expect(q('dapp-reject')?.getAttribute('class')).toBe('btn btn--primary')
    await hold('dapp-sign-hold')
    expect(a.approved).toBe(1)
    await tap('dapp-reject')
    expect(a.rejected).toBe(1)
  })

  it('raw hex bytes message omits the reassuring meaning line; typed data uses plain title', async () => {
    const hexMsg = '0xdeadbeef' as Hex
    const a = ask({
      message: {
        method: 'personal_sign',
        hash: hashMessage({ raw: hexMsg }),
        body: hexMsg,
        permit: false,
        view: { hex: hexMsg },
      },
    })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    expect(root.querySelector('.tx-msg__title')?.textContent).toBe('Sign a message')
    expect(root.querySelector('.tx-msg__meaning')).toBeNull()
    expect(root.textContent).not.toContain('No funds move')
  })

  it('an unlimited permit: PermitView, hash line, held to sign with Reject primary in the sheet’s foot', async () => {
    const token = getAddress('0x000000000000000000000000000000000000beef')
    const spender = getAddress('0x000000000000000000000000000000000000cafe')
    const permitData = {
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
      domain: { name: 'Mock', version: '1', chainId: 31337, verifyingContract: token },
      message: { owner: SAFE, spender, value: (2n ** 256n - 1n).toString(), nonce: '0', deadline: '1893456000' },
    }
    const { hash, view } = typedMessage([SAFE, JSON.stringify(permitData)], SAFE, 31337)
    const a = ask({
      message: {
        method: 'eth_signTypedData_v4',
        hash,
        body: JSON.stringify(permitData),
        permit: true,
        view,
      },
    })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    expect(root.querySelector('.tx-msg__title')?.textContent).toBe('Sign typed data')
    expect(root.querySelector('.tx-msg__meaning')?.textContent).toBe('Check the fields below before signing. No transaction is sent right now.')
    expect(q('permit')).not.toBeNull()
    expect(q('permit-warning')).not.toBeNull()
    expect(q('dapp-message-hash')?.getAttribute('data-value')).toBe(hash)
    expect(q('dapp-buttons')?.getAttribute('class')).toContain('screen-foot')
    expect(q('dapp-buttons')?.getAttribute('data-hold')).toBe('unlimited')
    expect(all('dapp-sign')).toHaveLength(0)
    expect(all('dapp-sign-hold')).toHaveLength(1)
    expect(q('dapp-reject')?.getAttribute('class')).toBe('btn btn--primary')
    await hold('dapp-sign-hold')
    expect(a.approved).toBe(1)
    await tap('dapp-reject')
    expect(a.rejected).toBe(1)
  })

  it('a rejected site transaction simulation never adds its token to Home; an approved one does', async () => {
    const airdrop = getAddress('0x00000000000000000000000000000000000a12d0')
    const payee = getAddress('0x00000000000000000000000000000000000000b0')
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    chain.setContract(airdrop, (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const result = ({ balanceOf: 1_000_000n, symbol: 'USDC', decimals: 6 } as Record<string, unknown>)[d.functionName]
      if (result === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
    })
    const transferTopic = toEventSelector('Transfer(address,address,uint256)')
    chain.intercept((m) =>
      m === 'eth_simulateV1'
        ? [
            {
              calls: [
                {
                  status: '0x1',
                  returnData: '0x0000000000000000000000000000000000000000000000000000000000000001',
                  logs: [
                    {
                      address: airdrop,
                      topics: [transferTopic, pad(SAFE, { size: 32 }), pad(payee, { size: 32 })],
                      data: pad(toHex(500_000n), { size: 32 }),
                    },
                  ],
                },
              ],
            },
          ]
        : undefined,
    )
    const callData = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [payee, 500_000n] })
    const tx = safeTx({ to: airdrop, data: callData, nonce: 0n })
    const siteTx: SiteTx = {
      review: { wallet: WALLET, intent: { kind: 'call', nonce: 0n, to: airdrop, value: 0n, data: callData }, tx, tree: undefined, quote: undefined, known: false, similar: [] },
      tx,
      ignored: [],
    }
    const reader = async () => chain.ctx()
    const rejectedAsk = ask({ id: 10, chain: chain.id, tx: siteTx })
    const db = await show(h(FlatReader.Provider, { value: reader }, h(FlatSiteAsk, { ask: rejectedAsk, offline: false, wallet: WALLET, sheet: true })))
    for (let i = 0; i < 100 && q('balance-changes')?.getAttribute('data-state') !== 'ran'; i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    expect(q('balance-changes')?.getAttribute('data-state')).toBe('ran')
    await tap('dapp-reject')
    expect(rejectedAsk.rejected).toBe(1)
    expect(await seenTokens(db, chain.id, SAFE)).not.toContain(airdrop)
    expect(await flatTokens(db, chain.id, SAFE)).not.toContain(airdrop)
    expect((await readFlatHoldings(db, { chain: chain.id, client: chain.ctx().client as never }, SAFE)).map((h) => h.token)).not.toContain(airdrop)

    await act(() => render(null, root as never))
    const approvedAsk = ask({ id: 11, chain: chain.id, tx: siteTx })
    await show(h(FlatReader.Provider, { value: reader }, h(FlatSiteAsk, { ask: approvedAsk, offline: false, wallet: WALLET, sheet: true })), db)
    for (let i = 0; i < 100 && q('balance-changes')?.getAttribute('data-state') !== 'ran'; i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    expect(q('balance-changes')?.getAttribute('data-state')).toBe('ran')
    await hold('flat-site-approve')
    expect(approvedAsk.approved).toBe(1)
    expect(await seenTokens(db, chain.id, SAFE)).toContain(airdrop)
    expect((await readFlatHoldings(db, { chain: chain.id, client: chain.ctx().client as never }, SAFE)).map((h) => h.token)).toContain(airdrop)
  })

  it('a transaction being checked: the title, the site’s head, the wallet’s words and Reject', async () => {
    const a = ask({ tx: 'checking' })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET }))
    expect(root.querySelector('.panel__title')?.textContent).toBe('A site asks for a transaction')
    expect(q('flat-site-checking')?.textContent).toBe('Checking the transaction, the Safe and the fee…')
    await tap('dapp-reject')
    expect(a.rejected).toBe(1)
  })

  it('refused: the refused bar’s note, the wallet’s reason right on top without a fold, then which site asked what, and Dismiss', async () => {
    const reason = 'Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.002 ETH.'
    const a = ask({ refused: reason })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET }))
    const note = q('dapp-refused')!
    expect(note.textContent).toContain('Winterlock refused a site’s request without asking you')
    expect(q('dapp-refused-fold')).toBeNull()
    expect(q('dapp-refused-why')?.textContent).toBe(reason)
    expect(q('dapp-refused-why')?.getAttribute('data-why')).toBe('wallet')
    expect(q('dapp-refused-asked')?.textContent).toBe(`${SITE} asked your Winterlock Wallet for a transaction. Nothing was signed.`)
    expect(note.children.map((c) => c.getAttribute('data-testid') ?? c.getAttribute('class'))).toEqual([
      'note__title',
      'dapp-refused-why',
      'dapp-refused-asked',
      'actions row',
    ])
    await tap('dapp-refused-dismiss')
    expect(a.rejected).toBe(1)
  })
})

describe('Option D site transaction review (PR #345 review findings)', () => {
  const SUPPLY_ABI = parseAbi([
    'function totalSupply() view returns (uint256)',
    'function decreaseAllowance(address spender, uint256 subtractedValue) returns (bool)',
    'function increaseAllowance(address spender, uint256 addedValue) returns (bool)',
    'function setApprovalForAll(address operator, bool approved)',
  ])
  const PERMIT2_ABI = parseAbi(['function approve(address token, address spender, uint160 amount, uint48 expiration)'])
  const TRANSFER_TOPIC = toEventSelector('Transfer(address,address,uint256)')
  const TRANSFER_SINGLE_TOPIC = toEventSelector('TransferSingle(address,address,address,uint256,uint256)')
  const OK_BOOL = '0x0000000000000000000000000000000000000000000000000000000000000001' as Hex
  const shortAddr = (a: Address) => `${a.slice(0, 8)}…${a.slice(-6)}`
  const waitState = async (state: string) => {
    for (let i = 0; i < 100 && q('balance-changes')?.getAttribute('data-state') !== state; i++) {
      await act(() => new Promise((r) => setTimeout(r, 10)))
    }
    expect(q('balance-changes')?.getAttribute('data-state')).toBe(state)
  }
  const makeSiteTx = (tx: ReturnType<typeof safeTx>, overrides?: Partial<SiteTx['review']>): SiteTx => ({
    review: {
      wallet: WALLET,
      intent: { kind: 'call', nonce: tx.nonce, to: tx.to, value: tx.value, data: tx.data },
      tx,
      tree: undefined,
      quote: undefined,
      known: false,
      similar: [],
      ...overrides,
    },
    tx,
    ignored: [],
  })

  it('renders ALL 4 asset kinds (ETH, ERC-20, ERC-721, ERC-1155), multi-moves without truncation, token/collection ShortAddr, dialog heading, and Safe ShortAddr', async () => {
    const usdc = getAddress('0x000000000000000000000000000000000000c001')
    const nft721 = getAddress('0x000000000000000000000000000000000000c721')
    const nft1155 = getAddress('0x0000000000000000000000000000000000001155')
    const router = getAddress('0x00000000000000000000000000000000000ba5ca')
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0, balance: parseEther('10') })
    chain.setContract(usdc, (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const res = ({ balanceOf: 100_000_000n, symbol: 'USDC', decimals: 6 } as Record<string, unknown>)[d.functionName]
      if (res === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result: res } as never)
    })
    chain.intercept((m) =>
      m === 'eth_simulateV1'
        ? [
            {
              calls: [
                {
                  status: '0x1',
                  returnData: '0x0000000000000000000000000000000000000000000000000000000000000001',
                  logs: [
                    // 0.5 ETH out
                    { address: ETH_LOG_SIMULATE, topics: [TRANSFER_TOPIC, pad(SAFE, { size: 32 }), pad(router, { size: 32 })], data: pad(toHex(parseEther('0.5')), { size: 32 }) },
                    // 2.5 USDC out
                    { address: usdc, topics: [TRANSFER_TOPIC, pad(SAFE, { size: 32 }), pad(router, { size: 32 })], data: pad(toHex(2_500_000n), { size: 32 }) },
                    // ERC-721 #7 in (4 topics, empty data)
                    { address: nft721, topics: [TRANSFER_TOPIC, pad(router, { size: 32 }), pad(SAFE, { size: 32 }), pad(toHex(7n), { size: 32 })], data: '0x' },
                    // ERC-1155 3 of token #9 in
                    {
                      address: nft1155,
                      topics: [TRANSFER_SINGLE_TOPIC, pad(router, { size: 32 }), pad(router, { size: 32 }), pad(SAFE, { size: 32 })],
                      data: encodeAbiParameters([{ type: 'uint256' }, { type: 'uint256' }], [9n, 3n]),
                    },
                  ],
                },
              ],
            },
          ]
        : undefined,
    )
    const tx = safeTx({ to: router, value: parseEther('0.5'), data: '0x12345678', nonce: 0n })
    const a = ask({ id: 20, chain: chain.id, tx: makeSiteTx(tx) })
    await show(h(FlatReader.Provider, { value: async () => chain.ctx() }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')

    // All 4 moves emitted exactly once (never truncated or duplicated)
    const rows = all('balance-change')
    expect(rows).toHaveLength(4)
    expect(rows.map((el) => `${el.getAttribute('data-dir')} ${el.getAttribute('data-asset')} ${el.getAttribute('data-amount')}`)).toEqual([
      `out eth ${parseEther('0.5')}`,
      `out erc20:${usdc.toLowerCase()} 2500000`,
      `in erc721:${nft721.toLowerCase()}:7 1`,
      `in erc1155:${nft1155.toLowerCase()}:9 3`,
    ])
    const summaryText = q('tx-summary')!.textContent
    expect(summaryText).toContain('0.5 ETH')
    expect(summaryText).toContain('2.5 USDC')
    expect(summaryText).toContain(`token ${shortAddr(usdc)}`)
    expect(summaryText).toContain('NFT #7')
    expect(summaryText).toContain(`collection ${shortAddr(nft721)}`)
    expect(summaryText).toContain('3 of token #9')
    expect(summaryText).toContain(`collection ${shortAddr(nft1155)}`)
    // Dialog heading & Safe address in Wallet row
    expect(root.querySelector('h2.sr-only')?.textContent).toBe('Review transaction')
    expect(root.querySelector('.tx-receipt')?.textContent).toContain(shortAddr(SAFE))
  })

  it('listed ERC-20 transfer keeps literal space "1.5 TST", shows token ShortAddr, and renders extra simulated moves without duplicating balance-change testids', async () => {
    const payee = getAddress('0x4444444444444444444444444444444444444444')
    const bonus = getAddress('0x000000000000000000000000000000000000b005')
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    chain.setContract(TST.address, (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const res = ({ balanceOf: 10_000_000n, symbol: 'TST', decimals: 6 } as Record<string, unknown>)[d.functionName]
      if (res === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result: res } as never)
    })
    chain.setContract(bonus, (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const res = ({ balanceOf: 0n, symbol: 'BNS', decimals: 6 } as Record<string, unknown>)[d.functionName]
      if (res === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result: res } as never)
    })
    chain.intercept((m) =>
      m === 'eth_simulateV1'
        ? [
            {
              calls: [
                {
                  status: '0x1',
                  returnData: OK_BOOL,
                  logs: [
                    { address: TST.address, topics: [TRANSFER_TOPIC, pad(SAFE, { size: 32 }), pad(payee, { size: 32 })], data: pad(toHex(1_500_000n), { size: 32 }) },
                    { address: bonus, topics: [TRANSFER_TOPIC, pad(payee, { size: 32 }), pad(SAFE, { size: 32 })], data: pad(toHex(500_000n), { size: 32 }) },
                  ],
                },
              ],
            },
          ]
        : undefined,
    )
    const data = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [payee, 1_500_000n] })
    const tx = safeTx({ to: TST.address, data, nonce: 0n })
    const a = ask({
      id: 21,
      chain: 31337,
      tx: makeSiteTx(tx, { intent: { kind: 'erc20', nonce: 0n, token: TST, to: payee, amount: 1_500_000n }, known: false }),
    })
    const localCtx = () => {
      const c = chain.ctx()
      return Promise.resolve({ ...c, chain: { ...c.chain, id: 31337 } })
    }
    await show(h(FlatReader.Provider, { value: localCtx }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')

    const summary = q('tx-summary')!.textContent
    expect(summary).toContain('1.5 TST')
    expect(summary).not.toContain('1.5TST')
    expect(summary).toContain(`token ${shortAddr(TST.address)}`)
    expect(summary).toContain('0.5 BNS')
    expect(summary).toContain(`token ${shortAddr(bonus)}`)
    expect(summary).toContain('New address')
    expect(all('balance-change')).toHaveLength(2)
  })

  it('TxSiteBar uses SiteHead so a spoofed subdomain never cuts off the registrable domain', async () => {
    vi.stubGlobal('fetch', async () => new Response('xyz\norg\n'))
    const spoofed = 'https://app.uniswap.org.claim-rewards.xyz'
    const a = ask({ id: 22, origin: spoofed, message: { method: 'personal_sign', hash: hashMessage('Hello'), body: 'Hello', permit: false } })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    const originEl = q('dapp-origin')!
    for (let i = 0; i < 100 && !originEl.querySelector('.site-bar__sub'); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    expect(originEl.getAttribute('data-origin')).toBe(spoofed)
    expect(originEl.querySelector('[data-testid="site-head"]')).not.toBeNull()
    expect(originEl.querySelector('.site-bar__sub')?.textContent).toBe('app.uniswap.org.')
    expect(originEl.querySelector('.site-bar__domain')?.textContent).toBe('claim-rewards.xyz')
    expect(originEl.querySelector('.tx-site-bar__host')).toBeNull()
  })

  it('shows approveHash decoder warning OUTSIDE closed Details and an honest band summary', async () => {
    const otherSafe = getAddress('0x5Afe00000000000000000000000000000000cAfE')
    const txHash = `0x${'ab'.repeat(32)}` as Hex
    const data = `0xd4d9bdcd${txHash.slice(2)}` as Hex
    const tx = safeTx({ to: otherSafe, data, nonce: 0n })
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    chain.intercept((m) => (m === 'eth_simulateV1' ? [{ calls: [{ status: '0x1', returnData: OK_BOOL, logs: [] }] }] : undefined))
    const a = ask({ id: 23, chain: chain.id, tx: makeSiteTx(tx) })
    await show(h(FlatReader.Provider, { value: async () => chain.ctx() }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')

    expect(q('tx-summary')!.textContent).toContain('Approve Safe transaction')
    expect(q('tx-summary')!.textContent).toContain(shortAddr(otherSafe))
    expect(q('tx-summary')!.textContent).not.toContain('Call · approval')
    // Decoder warning visible once, OUTSIDE the closed Details fold
    const warnings = all('decode-warning')
    expect(warnings).toHaveLength(1)
    expect(warnings[0].textContent).toContain('This approves a transaction of another Safe')
    expect(q('flat-site-details')!.querySelector('[data-testid="decode-warning"]')).toBeNull()
  })

  it('never promotes an unverified 4byte selector guess to a decoded function name', async () => {
    const unknown = getAddress('0x000000000000000000000000000000000000d00d')
    // 0xf83d08ba is bundled as lock() in data/selectors.json, with no ERC-7730 descriptor for `unknown`
    const tx = safeTx({ to: unknown, data: '0xf83d08ba', nonce: 0n })
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    chain.intercept((m) => (m === 'eth_simulateV1' ? [{ calls: [{ status: '0x1', returnData: OK_BOOL, logs: [] }] }] : undefined))
    const a = ask({ id: 24, chain: chain.id, tx: makeSiteTx(tx) })
    await show(h(FlatReader.Provider, { value: async () => chain.ctx() }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    for (let i = 0; i < 100 && !q('readable-guess'); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
    expect(q('readable-guess')?.textContent).toContain('lock()')
    expect(root.querySelector('.tx-band__fn')?.textContent).toBe('Call 0xf83d08ba')
    expect(root.querySelector('.tx-band__fn')?.textContent).not.toContain('lock')
    expect(q('flat-site-details')!.querySelector('summary')?.textContent).toContain('Call 0xf83d08ba')
    expect(all('decode-warning')).toHaveLength(1)
    expect(all('decode-warning')[0].textContent).toContain('Not decoded')
  })

  it('approvals: decreaseAllowance says "Lower allowance by", Permit2 shows expiry + aboveHeld, supply-unlimited distinguishes practically unlimited, and multi-allowances render all', async () => {
    const tok = getAddress('0x000000000000000000000000000000000000a001')
    const col = getAddress('0x000000000000000000000000000000000000c011')
    const spender = getAddress('0x5555555555555555555555555555555555555555')
    const makeChain = (held: bigint, supply: bigint) => {
      const chain = new ChainStandIn()
      chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
      chain.setContract(tok, (data) => {
        const d = decodeFunctionData({ abi: [...ERC20_ABI, ...SUPPLY_ABI], data })
        const res = ({ balanceOf: held, symbol: 'TOK', decimals: 6, totalSupply: supply } as Record<string, unknown>)[d.functionName]
        if (res === undefined) throw revert()
        return encodeFunctionResult({ abi: [...ERC20_ABI, ...SUPPLY_ABI], functionName: d.functionName, result: res } as never)
      })
      chain.intercept((m) => (m === 'eth_simulateV1' ? [{ calls: [{ status: '0x1', returnData: OK_BOOL, logs: [] }] }] : undefined))
      return chain
    }

    // 1) decreaseAllowance
    const decData = encodeFunctionData({ abi: SUPPLY_ABI, functionName: 'decreaseAllowance', args: [spender, 1_000_000n] })
    const decChain = makeChain(500_000n, 10n ** 12n)
    await show(h(FlatReader.Provider, { value: async () => decChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 25, chain: decChain.id, tx: makeSiteTx(safeTx({ to: tok, data: decData, nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')
    expect(q('tx-summary')!.textContent).toContain('Lower allowance by')
    expect(q('tx-summary')!.textContent).toContain('1 TOK')
    expect(q('tx-summary')!.textContent).toContain(`token ${shortAddr(tok)}`)
    expect(q('tx-summary')!.textContent).not.toContain('Allow ')
    expect(all('balance-change-allowance')).toHaveLength(1)
    expect(q('balance-change-above-held')).toBeNull()

    // 2) Permit2 with expiry + aboveHeld (5 TOK allowed while Safe holds 1 TOK)
    await act(() => render(null, root as never))
    const p2Data = encodeFunctionData({ abi: PERMIT2_ABI, functionName: 'approve', args: [tok, spender, 5_000_000n, 1893456000] })
    const p2Chain = makeChain(1_000_000n, 10n ** 12n)
    await show(h(FlatReader.Provider, { value: async () => p2Chain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 26, chain: p2Chain.id, tx: makeSiteTx(safeTx({ to: PERMIT2, data: p2Data, nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')
    expect(q('tx-summary')!.textContent).toContain('Allow through Permit2')
    expect(q('tx-summary')!.textContent).toContain('until 2030-01-01 00:00 UTC')
    expect(q('tx-summary')!.textContent).toContain(`token ${shortAddr(tok)}`)
    expect(q('balance-change-above-held')?.textContent).toContain('More than your wallet holds now')
    expect(all('balance-change-allowance')).toHaveLength(1)

    // 3) Practically unlimited (> totalSupply, < MAX_UINT256)
    await act(() => render(null, root as never))
    const supData = encodeFunctionData({ abi: ERC20_ABI, functionName: 'approve', args: [spender, 2_000_000n] })
    const supChain = makeChain(500_000n, 1_000_000n)
    await show(h(FlatReader.Provider, { value: async () => supChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 27, chain: supChain.id, tx: makeSiteTx(safeTx({ to: tok, data: supData, nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')
    expect(q('tx-summary')!.textContent).toContain('Practically unlimited TOK')
    expect(q('balance-change-allowance')?.getAttribute('data-unlimited')).toBe('yes')
    expect(q('balance-change-allowance')?.getAttribute('data-unlimited-by')).toBe('supply')
    expect(q('allowance-practically-unlimited')?.textContent).toContain('more than all of this token that exists')
    expect(all('decode-warning')).toHaveLength(1)

    // 4) Multiple allowances in a batch: renders every allowance via AllowanceLine (no truncation/duplication)
    await act(() => render(null, root as never))
    const bTx = batchTx(
      [
        { to: tok, value: 0n, data: encodeFunctionData({ abi: ERC20_ABI, functionName: 'approve', args: [spender, MAX_UINT256] }) },
        { to: col, value: 0n, data: encodeFunctionData({ abi: SUPPLY_ABI, functionName: 'setApprovalForAll', args: [spender, true] }) },
      ],
      0n,
    )
    const batchChain = makeChain(500_000n, 10n ** 12n)
    await show(h(FlatReader.Provider, { value: async () => batchChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 28, chain: batchChain.id, tx: makeSiteTx(bTx) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')
    expect(q('balance-changes-allowances')).not.toBeNull()
    expect(all('balance-change-allowance')).toHaveLength(2)
    expect(q('balance-changes-allowances')!.textContent).toContain(shortAddr(tok))
    expect(q('balance-changes-allowances')!.textContent).toContain(shortAddr(col))
  })

  it('unlisted ERC-20 with RPC down shows raw units (never invents 18 decimals) and omits wrong "New address"', async () => {
    const unlisted = getAddress('0x000000000000000000000000000000000000f00d')
    const payee = getAddress('0x4444444444444444444444444444444444444444')
    const data = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [payee, 1_500_000n] })
    const tx = safeTx({ to: unlisted, data, nonce: 0n })
    const a = ask({ id: 29, chain: 31337, tx: makeSiteTx(tx, { known: false }) })
    await show(h(FlatReader.Provider, { value: async () => { throw new Error('rpc down') } }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    await waitState('error')

    const summary = q('tx-summary')!.textContent
    expect(summary).toContain('1500000 units of the token')
    expect(summary).not.toContain('0.0000000000015')
    expect(summary).toContain(`token ${shortAddr(unlisted)}`)
    expect(summary).not.toContain('New address')
  })

  it('look-alike warning renders full Addr blocks rather than shortened address', async () => {
    const payee = getAddress('0x4444444444444444444444444444444444444444')
    const similar = getAddress('0x444444441234567890abcdef1234567844444444')
    const tx = safeTx({ to: payee, value: parseEther('0.1'), nonce: 0n })
    const chain = new ChainStandIn()
    chain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0, balance: parseEther('1') })
    chain.intercept((m) => (m === 'eth_simulateV1' ? [{ calls: [{ status: '0x1', returnData: OK_BOOL, logs: [] }] }] : undefined))
    const a = ask({
      id: 30,
      chain: chain.id,
      tx: makeSiteTx(tx, { intent: { kind: 'eth', nonce: 0n, to: payee, value: parseEther('0.1') }, similar: [similar] }),
    })
    await show(h(FlatReader.Provider, { value: async () => chain.ctx() }, h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')

    const warn = q('look-alike')!
    expect(warn).not.toBeNull()
    expect(warn.querySelector('.addr-short')).toBeNull()
    // Full 40 hex chars present across AddrBlocks
    expect(warn.textContent.replace(/\s+/g, '')).toContain(similar)
  })

  it('estimate states (used, not-run, checked fails) and largeOutflows (Large fee vs Large outflow with asset name)', async () => {
    const target = getAddress('0x000000000000000000000000000000000000cafe')

    // 1) used nonce
    const usedChain = new ChainStandIn()
    usedChain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 2 })
    await show(h(FlatReader.Provider, { value: async () => usedChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 31, chain: usedChain.id, tx: makeSiteTx(safeTx({ to: target, data: '0x12345678', nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('used')
    expect(q('balance-changes')?.textContent).toContain('Not simulated: nonce 0 is used already.')

    // 2) not-run (endpoint lacks methods)
    await act(() => render(null, root as never))
    const noMethodChain = new ChainStandIn()
    noMethodChain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    noMethodChain.fail('eth_simulateV1', 'Method not found')
    noMethodChain.fail('debug_traceCall', 'Method not found')
    noMethodChain.fail('eth_call', 'state override not supported', (p) => !!p[2])
    await show(h(FlatReader.Provider, { value: async () => noMethodChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 32, chain: noMethodChain.id, tx: makeSiteTx(safeTx({ to: target, data: '0x12345678', nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('not-run')
    expect(q('balance-changes')?.textContent).toContain('Your RPC endpoint can’t run it ahead of time')

    // 3) checked (fails via eth_call)
    await act(() => render(null, root as never))
    const checkedChain = new ChainStandIn()
    checkedChain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0 })
    checkedChain.fail('eth_simulateV1', 'Method not found')
    checkedChain.fail('debug_traceCall', 'Method not found')
    checkedChain.fail('eth_call', 'execution reverted: nope', (p) => !!p[2])
    await show(h(FlatReader.Provider, { value: async () => checkedChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 33, chain: checkedChain.id, tx: makeSiteTx(safeTx({ to: target, data: '0x12345678', nonce: 0n })) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('checked')
    expect(q('balance-changes-not-run')?.getAttribute('data-checked')).toBe('fails')
    expect(q('balance-changes-fails')?.textContent).toContain('It could only check whether your wallet’s call fails now: it does')

    // 4) Large fee (feeOnly) vs Large outflow (asset named)
    await act(() => render(null, root as never))
    const usdc = getAddress('0x000000000000000000000000000000000000c001')
    const outChain = new ChainStandIn()
    outChain.addSafe({ address: SAFE, owners: [OWNER], threshold: 1, nonce: 0, balance: parseEther('0.001') })
    outChain.setContract(usdc, (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const res = ({ balanceOf: 10_000_000n, symbol: 'USDC', decimals: 6 } as Record<string, unknown>)[d.functionName]
      if (res === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result: res } as never)
    })
    outChain.intercept((m) =>
      m === 'eth_simulateV1'
        ? [
            {
              calls: [
                {
                  status: '0x1',
                  returnData: OK_BOOL,
                  logs: [{ address: usdc, topics: [TRANSFER_TOPIC, pad(SAFE, { size: 32 }), pad(target, { size: 32 })], data: pad(toHex(8_000_000n), { size: 32 }) }],
                },
              ],
            },
          ]
        : undefined,
    )
    // Fee of 0.0008 ETH out of 0.001 ETH held (80% feeOnly) + 8 USDC out of 10 USDC held (80% outflow)
    const feeTx = safeTx({ to: target, data: '0x12345678', nonce: 0n, safeTxGas: 800_000n, baseGas: 0n, gasPrice: 1_000_000_000n, refundReceiver: OWNER })
    await show(h(FlatReader.Provider, { value: async () => outChain.ctx() }, h(FlatSiteAsk, { ask: ask({ id: 34, chain: outChain.id, tx: makeSiteTx(feeTx) }), offline: false, wallet: WALLET, sheet: true })))
    await waitState('ran')
    const outflows = all('large-outflow')
    expect(outflows).toHaveLength(2)
    const feeWarn = outflows.find((el) => el.getAttribute('data-fee-only') === 'yes')!
    expect(feeWarn.getAttribute('data-asset')).toBe('eth')
    expect(feeWarn.textContent).toContain('Large fee:')
    expect(feeWarn.textContent).toContain('ETH')
    const tokWarn = outflows.find((el) => el.getAttribute('data-asset') === `erc20:${usdc.toLowerCase()}`)!
    expect(tokWarn.getAttribute('data-fee-only')).toBeNull()
    expect(tokWarn.textContent).toContain('Large outflow:')
    expect(tokWarn.textContent).toContain('USDC')
  })

  it('isFullSiteAsk classifies full-screen site requests in one place', () => {
    expect(isFullSiteAsk(undefined)).toBe(false)
    expect(isFullSiteAsk(ask({}))).toBe(false)
    expect(isFullSiteAsk(ask({ tx: 'checking' }))).toBe(false)
    expect(isFullSiteAsk(ask({ refused: 'nope' }))).toBe(false)
    expect(isFullSiteAsk(ask({ message: { method: 'personal_sign', hash: '0x1', body: 'hi', permit: false, check: { refused: 'no' } } }))).toBe(false)
    expect(isFullSiteAsk(ask({ message: { method: 'personal_sign', hash: '0x1', body: 'hi', permit: false } }))).toBe(true)
    expect(isFullSiteAsk(ask({ tx: makeSiteTx(safeTx({ to: OWNER, nonce: 0n })) }))).toBe(true)
  })

  it('Addr with iconCopy uses static aria-label "Copy" and announces "Copied" once in the live region', async () => {
    const writeText = vi.fn(async () => {})
    vi.stubGlobal('navigator', { clipboard: { writeText } })
    await show(h(Addr, { value: SAFE, label: 'Safe', iconCopy: true }))
    const btn = root.querySelector('button.addr__copy--icon') as MiniElement
    const live = root.querySelector('[aria-live="polite"]') as MiniElement
    expect(btn.getAttribute('aria-label')).toBe('Copy')
    expect(live.textContent).toBe('')
    await act(() => btn.click())
    await act(() => new Promise((r) => setTimeout(r, 0)))
    expect(writeText).toHaveBeenCalledWith(SAFE)
    expect(btn.getAttribute('aria-label')).toBe('Copy')
    expect(btn.getAttribute('class')).toContain('is-done')
    expect(live.textContent).toBe('Copied')
  })
})
