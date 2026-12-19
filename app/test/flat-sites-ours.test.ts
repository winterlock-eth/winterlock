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
import { type Hex, decodeFunctionData, encodeFunctionData, encodeFunctionResult, getAddress, hashMessage, pad, toEventSelector, toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { GUARD_MS } from '../src/lib/click-guard'
import { openDb } from '../src/lib/db'
import { typedMessage } from '../src/lib/dapp-message'
import type { FlatAsk, SiteTx } from '../src/lib/flat-dapps'
import { flatTokens, readFlatHoldings } from '../src/lib/flat-home'
import { seenTokens } from '../src/lib/held-tokens'
import { ERC20_ABI, safeTx } from '../src/lib/safe'
import { soloSafe } from '../src/lib/solo'
import { FlatReader } from '../src/screens/flat-site-review'
import { FlatConnectedSites, FlatSiteAsk, FlatSiteBar } from '../src/screens/flat-sites'
import { HOLD_MS } from '../src/ui'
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
    expect(rows.map((r) => r.textContent)).toEqual([`${SITE} sees your wallet Disconnect`, 'http://127.0.0.1:5300 sees your wallet Disconnect'])
    expect(all('dapp-move')).toHaveLength(0)
    await act(() => (rows[1].querySelector('[data-testid="dapp-disconnect"]') as MiniElement).click())
    expect(off).toEqual(['http://127.0.0.1:5300'])
    expect(q('dapp-sites-none')).toBeNull()
    await act(() => render(null, root as never))
    // from a team Safe's home: the wallet's Safe, its address after "your wallet"
    await show(h(FlatConnectedSites, { connected: [site(SITE)], here: { chain: 31337, safe: getAddress('0x5afe00000000000000000000000000000000beef') } }))
    expect(q('dapp-site')?.textContent).toContain(`${SITE} sees your wallet 0x`)
    await act(() => render(null, root as never))
    await show(h(FlatConnectedSites, { connected: [], here: { chain: 31337, safe: SAFE } }))
    expect([q('dapp-sites-none')?.textContent, all('dapp-site')]).toEqual(['None yet', []])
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

  it('a message: signed as your wallet, the message, its hash line, the signature’s fold, Sign and Reject in the sheet’s foot', async () => {
    const hash = hashMessage('Sign in to App Example.')
    const a = ask({ message: { method: 'personal_sign', hash, body: 'Sign in to App Example.', permit: false } })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET, sheet: true }))
    expect(root.querySelector('.panel__title')?.textContent).toBe('A site asks for a signature')
    expect(root.querySelectorAll('.panel__title')[1]?.textContent).toBe('Sign as your wallet')
    expect(q('dapp-message')?.textContent).toBe('Sign in to App Example.')
    expect(q('dapp-message-hash')?.getAttribute('data-value')).toBe(hash)
    expect(root.textContent).toContain('Message hash')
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

  it('a guarded 32-byte hash: warning, hash line, held to sign with Reject primary in the sheet’s foot', async () => {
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

  it('refused: the refused bar’s note, which site asked what, the wallet’s reason open, Dismiss', async () => {
    const reason = 'Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.002 ETH.'
    const a = ask({ refused: reason })
    await show(h(FlatSiteAsk, { ask: a, offline: false, wallet: WALLET }))
    expect(q('dapp-refused')?.textContent).toContain('Winterlock refused a site’s request without asking you')
    expect(q('dapp-refused-asked')?.textContent).toBe(`${SITE} asked your Winterlock Wallet for a transaction. Nothing was signed.`)
    expect(q('dapp-refused-fold')?.getAttribute('open')).not.toBeNull()
    expect(q('dapp-refused-why')?.textContent).toBe(reason)
    await tap('dapp-refused-dismiss')
    expect(a.rejected).toBe(1)
  })
})
