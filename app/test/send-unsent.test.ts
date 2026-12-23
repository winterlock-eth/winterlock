// Try again on a payment that never left (screens/send.tsx, SendOver) leads to a fresh review of the
// same, held anew; a tap while the payment's screen shows signs nothing twice.
// Rendered into a small DOM (test/mini-dom.ts) through a small port.

import { h, render } from 'preact'
import { useState } from 'preact/hooks'
import { act } from 'preact/test-utils'
import { getAddress } from 'viem'
import { afterEach, beforeEach, expect, it, vi } from 'vitest'
import type { SendPort, SendReview } from '../src/lib/send-port'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

vi.mock('../src/lib/recipient-book', async (orig) => ({ ...(await orig<typeof import('../src/lib/recipient-book')>()), addressBook: async () => [] }))

const { AppContext } = await import('../src/app')
const { WalletContext } = await import('../src/wallet-context')
const { SEND_HOLD } = await import('../src/lib/send-hold')
const { Send } = await import('../src/screens/send')

const CHAIN = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const REVIEW = { to: TO, amount: 10n ** 16n, decimals: 18, unit: 'ETH', nonce: 5, fee: null, less: false, check: null, listed: [] } as unknown as SendReview

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const settle = async (ms = 0) => {
  for (let i = 0; i < 4; i++) await act(() => new Promise<void>((r) => setTimeout(r, ms)))
}
const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)

it('a fresh review of the same, with its hold; one signature for one hold', async () => {
  const signed = vi.fn()
  let unsent = () => {}
  const review = vi.fn(async () => REVIEW)
  function Host() {
    const [over, setOver] = useState(false)
    const [again, setAgain] = useState(0)
    unsent = () => (setOver(false), setAgain(again + 1))
    const port = {
      chain: CHAIN, safe: SAFE, homeChain: CHAIN, network: 'Sepolia', canOther: false,
      paths: { home: '/', list: '/send', pick: () => '/send' },
      own: { accounts: [], wallets: [] },
      rows: async () => [],
      token: async () => ({ label: { symbol: 'ETH', decimals: 18 }, balance: 10n ** 18n }),
      quotes: async () => null,
      review,
      sign: async () => (signed(), setOver(true)),
    } as unknown as SendPort
    return h(Send, { port, token: null, over: over ? h('p', { 'data-testid': 'over' }, 'Sending') : undefined, again })
  }
  const app = { env: { db: {}, core: {} }, safeAccount: null, reload: async () => {} }
  await act(() => render(h(WalletContext.Provider, { value: { env: app.env } as never }, h(AppContext.Provider, { value: app as never }, h(Host, {}))), root as never))
  await settle()
  const type = async (id: string, value: string) => {
    const el = q(id)! as MiniElement & { value: string }
    el.value = value
    await act(() => void el.dispatchEvent(new DomEvent('input', { bubbles: true })))
  }
  await type('amount-input', '0.01')
  await type('to-input', TO)
  await settle()
  await act(() => void q('review')!.closest('form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
  await settle()
  expect(review).toHaveBeenCalledTimes(1)
  await act(() => void q('hold-send')!.dispatchEvent(new DomEvent('pointerdown', { bubbles: true })))
  await settle(SEND_HOLD.ms / 3)
  expect(signed).toHaveBeenCalledTimes(1)
  // the payment's screen in the review's place: no hold left to press
  expect([q('over')?.textContent, q('hold-send'), q('error')]).toEqual(['Sending', null, null])
  await act(() => unsent())
  await settle()
  expect(review).toHaveBeenCalledTimes(2)
  expect([q('over'), q('error'), !!q('hold-send')]).toEqual([null, null, true])
  expect(signed).toHaveBeenCalledTimes(1)
})
