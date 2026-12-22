import assert from 'node:assert/strict'
import { encodeFunctionData, getAddress, parseAbi } from 'viem'

const TOKEN = parseAbi([
  'function transfer(address to, uint256 amount) returns (bool)',
  'function approve(address spender, uint256 amount) returns (bool)',
  'function balanceOf(address) view returns (uint256)',
  'function allowance(address, address) view returns (uint256)',
])
const call = (functionName, args) => encodeFunctionData({ abi: TOKEN, functionName, args })

// A local page sends transactions through the EIP-6963 provider to the side panel (#271): a token
// payment and a contract call that the member reviews and approves, one the member rejects and
// requests the wallet refuses. `pending`: the ordinary wallet also loses one approval's delivery,
// refuses the page's next transaction while it is pending and cancels it on the pending screen.
export async function exerciseSiteTransactions({ panel, el, page, client, account, token, safe, url, visit, pending }) {
  const recipient = getAddress('0x4444444444444444444444444444444444444444')
  const spender = getAddress('0x5555555555555555555555555555555555555555')
  const read = (functionName, args) => client.readContract({ address: token, abi: TOKEN, functionName, args })
  const [owner] = await client.readContract({ address: safe, abi: parseAbi(['function getOwners() view returns (address[])']), functionName: 'getOwners' })
  const funded = await client.sendTransaction({ chain: null, account, to: token, data: call('transfer', [safe, 5_000_000n]) })
  assert.equal((await client.waitForTransactionReceipt({ hash: funded })).status, 'success')
  // The page's answer: { result } or { code, message }.
  const ask = (method, params = []) => page.evaluate(async args => {
    try { return { result: await window.wallet.request(args) } } catch (e) { return { code: e.code, message: e.message } }
  }, { method, params })
  const send = fields => ask('eth_sendTransaction', [{ from: safe, ...fields }])
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  const review = async kind => {
    await panel.until(`${el('flat-site-tx')}?.dataset.kind === ${JSON.stringify(kind)}`, `${kind} review`, 60_000)
    assert.equal(await panel.eval(el('dapp-origin') + '.dataset.origin'), url)
  }

  await visit()
  const joined = ask('eth_requestAccounts')
  await panel.until(el('dapp-origin') + ' !== null', 'connection request')
  assert.equal(await panel.eval(el('dapp-origin') + '.dataset.origin'), url)
  await panel.click('site-bar-next')
  await panel.click('site-bar-grant')
  await panel.until(el('flat-site') + ' === null', 'connection approved')
  assert.deepEqual(await joined, { result: [safe] })

  // Reads from the local chain; batches and other methods refused.
  assert.equal(BigInt((await ask('eth_blockNumber')).result), await client.getBlockNumber())
  assert.equal(BigInt((await ask('eth_call', [{ to: token, data: call('balanceOf', [safe]) }, 'latest'])).result), 5_000_000n)
  // The latest block, as site libraries read it for fee estimates.
  const latest = await ask('eth_getBlockByNumber', ['latest', false])
  assert.equal(BigInt(latest.result?.number ?? -1), await client.getBlockNumber(), JSON.stringify(latest))
  for (const [method, params] of [['wallet_sendCalls', [{ calls: [{ to: token }] }]], ['eth_sign', [safe, '0x00']], ['eth_getProof', [safe, [], 'latest']]])
    assert.equal((await ask(method, params)).code, 4200)
  // Refused before any review.
  assert.equal((await ask('eth_sendTransaction', [{ from: owner, to: token }])).code, -32602)
  assert.equal((await send({ to: token, chainId: '0x1' })).code, -32602)
  // Refused by the wallet's checks: a call to the Safe's owner. The panel says why.
  const toOwner = await send({ to: owner, data: '0x12345678' })
  assert.equal(toOwner.code, -32602)
  assert.match(toOwner.message, /owner/)
  await panel.until(el('dapp-refused-why') + '?.textContent.includes("owner")', 'refusal shown')
  await panel.click('dapp-refused-dismiss')
  await panel.until(el('dapp-refused') + ' === null', 'refusal dismissed')

  // A token payment, reviewed as one; the site's gas and nonce are ignored.
  const paying = send({ to: token, data: call('transfer', [recipient, 1_500_000n]), gas: '0x5208', nonce: '0x9' })
  await review('erc20')
  assert.ok(await panel.eval(`${el('flat-site-tx')}.querySelector('[data-testid="tx-summary"]').textContent.includes("1.5")`))
  assert.ok(await panel.eval(`${el('flat-site-tx')}.querySelector('[data-testid="tx-summary"]').textContent.includes("TST")`))
  assert.equal(await panel.eval(el('flat-site-ignored') + '.dataset.fields'), 'gas,nonce')
  // The run on the local chain shows the token leaving the Safe.
  await panel.until(`${el('balance-changes')}?.dataset.state === 'ran'`, 'balance changes')
  assert.equal(await panel.eval(`[...document.querySelectorAll('[data-testid="balance-change"]')].map(li => li.dataset.dir + ' ' + li.dataset.asset + ' ' + li.dataset.amount).join()`),
    `out erc20:${token.toLowerCase()} 1500000`)
  await hold('flat-site-approve')
  const paid = await paying
  await panel.until(el('flat-site') + ' === null', 'payment approved')
  assert.match(paid.result ?? '', /^0x[0-9a-f]{64}$/, JSON.stringify(paid))
  assert.equal((await client.getTransactionReceipt({ hash: paid.result })).status, 'success')
  assert.equal(await read('balanceOf', [recipient]), 1_500_000n)

  // A contract call: TST's approve, with its allowance in the review.
  const calling = send({ to: token, data: call('approve', [spender, 2_000_000n]), value: '0x0' })
  await review('call')
  assert.equal(await panel.eval(`${el('flat-site-tx')}.querySelector('[data-testid="tx-summary"]').dataset.approval`), 'approve')
  await panel.until(`${el('balance-changes')}?.dataset.state === 'ran'`, 'call balance changes')
  assert.equal(await panel.eval(el('balance-change-allowance') + '.dataset.amount'), '2000000')
  await hold('flat-site-approve')
  const called = await calling
  await panel.until(el('flat-site') + ' === null', 'call approved')
  assert.equal((await client.getTransactionReceipt({ hash: called.result })).status, 'success')
  assert.equal(await read('allowance', [safe, spender]), 2_000_000n)

  // The member rejects one.
  const rejecting = send({ to: token, data: call('approve', [spender, 3n]) })
  await review('call')
  await panel.click('dapp-reject')
  await panel.until(el('flat-site') + ' === null', 'rejection')
  assert.equal((await rejecting).code, 4001)
  assert.equal(await read('allowance', [safe, spender]), 2_000_000n)

  if (pending) {
    // The next approval's delivery is lost after the wallet seals it: the page hears that it is
    // pending in the wallet, which shows the call on its pending screen and refuses the page's
    // next transaction until the member resolves it there.
    await panel.eval(`(() => {
      const original = window.fetch
      window.fetch = (url, init) => {
        const rpc = init?.body && JSON.parse(init.body)
        if (rpc?.method !== 'eth_sendTransaction') return original(url, init)
        window.fetch = original
        return Promise.resolve(Response.json({ jsonrpc: '2.0', id: rpc.id, error: { code: -32000, message: 'interrupted delivery' } }))
      }
    })()`)
    const lost = send({ to: token, data: call('approve', [spender, 7n]) })
    await review('call')
    await hold('flat-site-approve')
    const heard = await lost
    assert.equal(heard.code, -32000, JSON.stringify(heard))
    assert.match(heard.message, /pending/)
    await panel.until(el('pending-kind') + '?.dataset.kind === "call"', 'pending call', 60_000)
    // The submitting strip says it is still pending (#364).
    await panel.until(el('submit-strip-row') + '?.dataset.state === "pending"', 'strip still pending')
    assert.equal(await panel.eval(el('pending-call-to') + '.dataset.value'), token)
    const busy = await send({ to: token, data: call('approve', [spender, 8n]) })
    assert.equal(busy.code, -32002, JSON.stringify(busy))
    await panel.until(el('dapp-refused-why') + '?.textContent.includes("pending")', 'busy refusal shown')
    await panel.click('dapp-refused-dismiss')
    await panel.until(el('dapp-refused') + ' === null', 'busy refusal dismissed')
    await panel.click('check-receipt')
    await panel.until(el('error') + '?.textContent.includes("still open")', 'still pending')
    await panel.click('review-cancel')
    await panel.until(el('cancel-review') + ' !== null', 'cancellation review')
    await hold('hold-cancel')
    await panel.until(el('done') + '?.dataset.status === "cancelled"', 'cancellation receipt', 90_000)
    // Cancelled, the strip has gone.
    await panel.until(el('submit-strip-row') + ' === null', 'strip gone')
    assert.equal(await read('allowance', [safe, spender]), 2_000_000n)
    // The page is still connected, and may send again.
    assert.deepEqual((await ask('eth_accounts')).result, [safe])
  }
  console.log('Site token payment, contract call, rejection and refusals passed' + (pending ? ', with a lost delivery cancelled on the pending screen.' : '.'))
}
