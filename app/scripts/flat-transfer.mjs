import assert from 'node:assert/strict'
import { parseEther } from 'viem'

// Drive the actual side panel. Interrupt delivery after the vault commit,
// then verify the exact bytes that reach Anvil after a fresh review.
export async function exerciseWalletTransfer({ panel, el, client, safe, account }) {
  const to = '0x2222222222222222222222222222222222222222'
  const value = parseEther('0.1')
  const before = await client.getBalance({ address: to })
  const balance = () => client.getBalance({ address: to })
  const set = (id, value) => panel.eval(`${el(id)}.value = ${JSON.stringify(value)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  const funded = await client.sendTransaction({ chain: null, account, to: safe, value: parseEther('1') })
  assert.equal((await client.waitForTransactionReceipt({ hash: funded })).status, 'success')
  await panel.click('new-transfer')
  await panel.until(el('amount-input') + ' !== null', 'transfer amount')
  await set('to-input', to)
  await set('amount-input', '0.1000000000000000001')
  await panel.click('review')
  await panel.until(el('error') + '?.textContent.includes("18 decimal")', 'refuse rounding')
  await set('amount-input', '0.1')
  await panel.click('review')
  await panel.until(el('hold-send') + ' !== null', 'review')
  assert.ok(await panel.eval(el('review-summary') + '.textContent.includes("0.1")'))
  // A changed target cannot receive an approval, even with an unchanged nonce.
  await client.request({ method: 'anvil_setCode', params: [to, '0x00'] })
  await hold('hold-send')
  await panel.until(el('error') + '?.textContent.includes("without code")', 'check recipient again')
  assert.equal(await balance(), before)
  await client.request({ method: 'anvil_setCode', params: [to, '0x'] })
  await panel.click('edit-payment')
  await panel.click('review')
  await panel.eval(`(() => {
    const original = window.fetch
    window.fetch = (url, init) => {
      const rpc = init?.body && JSON.parse(init.body)
      if (rpc?.method !== 'eth_sendTransaction') return original(url, init)
      window.fetch = original
      window.dropped = rpc.params[0].data
      return Promise.resolve(Response.json({ jsonrpc: '2.0', id: rpc.id, error: { code: -32000, message: 'interrupted delivery' } }))
    }
  })()`)
  await hold('hold-send')
  await panel.until(el('send-pending') + ' !== null', 'sealed payment', 90_000)
  const hash = await panel.eval(el('pending-hash') + '.dataset.value')
  assert.equal(await balance(), before)
  await panel.click('check-receipt')
  await panel.until(el('error') + '?.textContent.includes("still open")', 'still pending')
  await panel.eval("location.hash = '#/setup/start/create'")
  await panel.until(el('retry-payment') + ' !== null && ' + el('error') + ' === null', 'reopen pending approval')
  assert.equal(await panel.eval(el('pending-hash') + '.dataset.value'), hash)
  assert.equal(await panel.eval(el('new-transfer') + ' === null'), true)
  await hold('retry-payment')
  await panel.until(el('done') + '?.dataset.status === "paid"', 'verified payment receipt', 90_000)
  assert.equal(await panel.eval(el('paid-to') + '.dataset.value'), to)
  const tx = await client.getTransaction({ hash: await panel.eval(el('done') + '.dataset.hash') })
  assert.equal(await panel.eval('window.dropped === ' + JSON.stringify(tx.input)), true)
  assert.equal(await balance(), before + value)
  assert.equal(await client.getBalance({ address: safe }), parseEther('0.9'))
  await panel.click('new-transfer')
  await panel.until(el('to-input') + ' !== null', 'recipient')
  await set('amount-input', '0.01')
  await set('to-input', to.slice(0, -1) + '3')
  await panel.click('review')
  await panel.until(el('look-alike') + ' !== null', 'warn about a similar address')
  await panel.eval("location.hash = '#/'")
  await panel.until(el('done') + '?.dataset.status === "paid"', 'reopen last receipt')
  assert.equal(await balance(), before + value)
  console.log('Wallet review, recipient recheck, exact signed retry and verified receipt passed.')
}
