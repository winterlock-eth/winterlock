import { afterEach, beforeEach, expect, it, vi } from 'vitest'
import { getAddress, toHex, zeroAddress } from 'viem'
import { LOW_ETH, LowEth, RelaySlowError, deliverFlat, flatRelayUrl, quoteFlat, withFlatRefund, RelayAwayError, relayerFailed } from '../src/lib/flat-relay'
import { safeTx, toService } from '../src/lib/safe'

const url = 'http://127.0.0.1:8547'
const chainId = 31337
const address = (n: number) => getAddress(toHex(n, { size: 20 }))
const safe = address(1)
const owner = address(2)
const feeAccount = address(3)
const wallet = { safe, owner, registration: toHex(4, { size: 32 }), balance: 100_000n, nonce: 0n }
const tx = safeTx({ to: address(5), value: 250n, nonce: 0n })
const hash = toHex(5, { size: 32 })
const txHash = toHex(6, { size: 32 })
const terms = { feeAccount, chains: [{ chainId, currencies: { ETH: null } }] }
const fields = {
  ...toService(tx), nonce: '0', baseGas: '35000', safeTxGas: '30000', gasPrice: '1', refundReceiver: feeAccount,
}
const quote = {
  chainId, safe, safeTx: fields, signers: [owner], safeTxHash: hash,
  total: '65000', debt: '0', currency: 'ETH', decimals: 18, token: null,
}
const record = {
  chainId, safe, safeTx: fields, nonce: '0', id: hash, status: 'included', txHash, currency: 'ETH',
  callSuccess: true, payment: '48000',
}
const fetch = vi.fn<typeof globalThis.fetch>()
const respond = (value: unknown) => fetch.mockResolvedValueOnce(Response.json(value))

beforeEach(() => {
  vi.stubEnv('VITE_FLAT_RELAYER', url)
  vi.stubGlobal('fetch', fetch.mockReset())
})
afterEach(() => {
  vi.unstubAllEnvs()
  vi.unstubAllGlobals()
})

it('says in plain words when the relayer or the network is slow, and what was sent then', async () => {
  const slow = () => fetch.mockRejectedValueOnce(new DOMException('The operation was aborted due to timeout', 'TimeoutError'))
  slow()
  const asked = await quoteFlat(chainId, wallet, tx).catch(e => e)
  expect(asked).toBeInstanceOf(RelaySlowError)
  expect(asked.message).toBe('The relayer didn’t answer in time. Try again in a minute.')
  slow()
  const sent = await deliverFlat({ url, chain: chainId, safe, hash, registration: wallet.registration }, tx, '0x12').catch(e => e)
  expect(sent.message).toBe('The network is taking longer than usual. What you approved can still go through. Try again in a minute.')
  // no answer at all: said in plain words, with the browser's own as the cause
  const raw = new TypeError('Failed to fetch')
  fetch.mockRejectedValueOnce(raw)
  const away = await quoteFlat(chainId, wallet, tx).catch(e => e)
  expect(away).toBeInstanceOf(RelayAwayError)
  expect(away.message).toBe('The relayer can’t be reached right now. Check your connection, or try again in a minute.')
  expect(away.cause).toBe(raw)
  expect(relayerFailed(away)).toBe(true)
  // any other failure of the request stays as it is, and counts as the relayer's too
  const other = new Error('lost response')
  fetch.mockRejectedValueOnce(other)
  expect(await quoteFlat(chainId, wallet, tx).catch(e => e)).toBe(other)
  expect(relayerFailed(other)).toBe(true)
})

it('allows direct execution only without a configured relay and restricts HTTP to loopback', async () => {
  for (const bad of ['https://example.com', 'http://127.0.0.1@evil.example', url + '/api', 'http://a@127.0.0.1'])
    expect(() => flatRelayUrl(bad)).toThrow('local relayer')
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  expect(await quoteFlat(chainId, wallet, tx)).toBeUndefined()
  expect(fetch).not.toHaveBeenCalled()
})

it('supplies only the signed payment and waits for the matching transaction', async () => {
  respond(terms)
  respond(quote)
  respond({ ...record, status: 'waiting' })
  respond(record)
  const q = (await quoteFlat(chainId, wallet, tx))!
  const payment = withFlatRefund(tx, q)
  expect(q.total).toBe(65000n)
  expect(await deliverFlat(q, payment, '0x1234')).toEqual({ hash: txHash, payment: 48000n })
  expect(fetch.mock.calls.map(([path]) => path)).toEqual([url + '/', url + '/quote', url + '/transactions', url + '/transactions/' + hash])
  expect(JSON.parse(String(fetch.mock.calls[2][1]?.body))).toEqual({ chainId, safe, safeTx: fields, signatures: '0x1234' })
  expect(JSON.parse(String(fetch.mock.calls[1][1]?.body))).toEqual({
    // the row of the key that will vote: a wallet can have several
    rows: { [wallet.owner]: String(1n << 64n) },
    chainId, safe, to: tx.to, value: '250', data: '0x', operation: 0, nonce: '0', currency: 'ETH',
  })
  for (const [, init] of fetch.mock.calls) expect(init).toMatchObject({ redirect: 'error', credentials: 'omit' })
})

it('checks all signed fields, currency, payer, signer, setup debt and quote arithmetic', async () => {
  for (const changes of [
    { chainId: 1 }, { safe: owner }, { signers: [feeAccount] }, { debt: '1' }, { total: '5' },
    { token: owner }, { currency: 'USDC' }, { decimals: 6 },
    ...[
      { to: owner }, { value: '777' }, { nonce: '1' }, { data: '0x12' }, { operation: 1 },
      { gasToken: safe }, { gasPrice: '5' }, { refundReceiver: zeroAddress }, { baseGas: '0' }, { safeTxGas: '0x99' },
    ].map(fieldsChanged => ({ safeTx: { ...fields, ...fieldsChanged } })),
  ]) {
    respond(terms)
    respond({ ...quote, ...changes })
    await expect(quoteFlat(chainId, wallet, tx)).rejects.toThrow()
  }
})

it('refuses in LOW_ETH’s words where the Safe’s ETH doesn’t cover what it sends and the fee (Q323)', async () => {
  // the quote's own sum: 250 wei sent and a fee of at most 65,000 wei, over 65,000 wei
  respond(terms)
  respond(quote)
  const over = await quoteFlat(chainId, { ...wallet, balance: 65000n }, tx).catch(e => e)
  expect(over).toBeInstanceOf(LowEth)
  expect([over.balance, over.value, over.fee]).toEqual([65000n, 250n, 65000n])
  expect(over.message).toBe(`${LOW_ETH.said} It holds 0.000000000000065 ETH, and this transaction sends 0.00000000000000025 ETH; the fee is up to 0.000001 ETH.`)
  // the relayer's refusal of the quote for it, in its words alone: no fee to name
  const local = (said: string, status = 400) => {
    respond(terms)
    fetch.mockResolvedValueOnce(Response.json({ error: said }, { status }))
    return quoteFlat(chainId, wallet, tx).catch(e => e)
  }
  const refused = await local('the Safe holds too little ETH to pay for this transaction and what it sends')
  expect(refused).toBeInstanceOf(LowEth)
  expect(refused.message).toBe(`${LOW_ETH.said} It holds 0.0000000000001 ETH, and this transaction sends 0.00000000000000025 ETH.`)
  // any other refusal in the relayer's words, as before
  for (const [said, status] of [['the Safe holds too little USDC or ETH to pay for this transaction and what it sends', 400], ['the Safe holds too little ETH to pay for this transaction and what it sends', 422]] as const) {
    const other = await local(said, status)
    expect(other).not.toBeInstanceOf(LowEth)
    expect(other.message).toBe(`The local relayer refused the request. ${said}`)
  }
})

it('refuses a shared Safe’s in its own words, as it pays its own fee (Q329)', async () => {
  // a team Safe's quote: the threshold's signers, no wallet's owner among them
  const team = { owners: [{ address: address(7), kind: 'key' as const }, { address: address(8), kind: 'key' as const }], threshold: 2n }
  const shared = { ...quote, signers: [address(7), address(8)] }
  respond(terms)
  respond(shared)
  const over = await quoteFlat(chainId, { ...wallet, balance: 65000n }, tx, team).catch(e => e)
  expect(over).toBeInstanceOf(LowEth)
  expect(over.message).toBe(`${LOW_ETH.shared} It holds 0.000000000000065 ETH, and this transaction sends 0.00000000000000025 ETH; the fee is up to 0.000001 ETH.`)
  expect(LOW_ETH.shared).toBe('This Safe needs more ETH to pay the fee for this transaction.')
  respond(terms)
  fetch.mockResolvedValueOnce(Response.json({ error: 'the Safe holds too little ETH to pay for this transaction and what it sends' }, { status: 400 }))
  const refused = await quoteFlat(chainId, wallet, tx, team).catch(e => e)
  expect(refused).toBeInstanceOf(LowEth)
  expect(refused.message).toBe(`${LOW_ETH.shared} It holds 0.0000000000001 ETH, and this transaction sends 0.00000000000000025 ETH.`)
  // the wallet's own, in the wallet's words
  expect(new LowEth(1n, 0n).message).toBe('Your wallet needs more ETH to pay the fee for this transaction. It holds 0.000000000000000001 ETH.')
})

it('rejects a replaced or failed transaction and never retries via another endpoint', async () => {
  respond(terms)
  respond(quote)
  const q = (await quoteFlat(chainId, wallet, tx))!
  const payment = withFlatRefund(tx, q)
  for (const changes of [
    { id: txHash }, { nonce: '1' }, { safe: owner }, { safeTx: { ...fields, to: owner } }, { currency: 'USDC' },
    { callSuccess: false }, { txHash: '' }, { status: 'refused' },
  ]) {
    respond({ ...record, ...changes })
    await expect(deliverFlat(q, payment, '0x')).rejects.toThrow()
  }
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  await expect(deliverFlat(q, payment, '0x')).rejects.toThrow('changed')
})
