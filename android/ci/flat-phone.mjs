// Disposable host qualification only. The harness observes the local Safe and
// replaces the camera and user. Each command launches a fresh phone process.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { readFileSync, unlinkSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { rehearseD6 } from '../../formal/flat-owner/d6.mjs'

const [binary, summary] = process.argv.slice(2)
const run = (dir, ...args) => execFileSync(binary, [dir, ...args], { encoding: 'utf8', stdio: 'pipe' }).trim()
const hex = data => '0x' + Buffer.from(data).toString('hex')
const result = await rehearseD6({
  create: dir => run(dir, 'create'),
  async exercise({ dir, live, safe, recipient, payment, client, safeRead, mine }) {
    const file = join(dir, 'reservations')
    const call = (action, ...args) => {
      const answer = run(dir, action, live, safe, ...args)
      if (action !== 'approve') return answer
      assert.match(answer, /^0x([0-9a-f]{2})+$/)
      return Buffer.from(answer.slice(2), 'hex')
    }
    call('bind')
    assert.equal(readFileSync(file).length, 32)
    assert.throws(() => call('bind'), /AlreadyExists/)
    const nonce = async () => String(await safeRead('nonce'))
    const pay = payment(1n)
    const changed = payment(2n)
    const at = await nonce()
    const shown = call('review', at, hex(pay.tx))
    assert.deepEqual(JSON.parse(shown), {
      to: recipient, value: '1', nonce: 0, second: false, cancel: false, repeat: false,
    })
    assert.throws(() => call('approve', at, hex(changed.tx), shown), /assertion/)
    assert.equal(readFileSync(file).length, 32)
    const proof = call('approve', at, hex(pay.tx), shown)
    const reserved = readFileSync(file)
    assert.equal(reserved.length, 32 + 40)
    const retry = call('review', at, hex(pay.tx))
    assert.deepEqual(JSON.parse(retry), { ...JSON.parse(shown), repeat: true })
    assert.deepEqual(call('approve', at, hex(pay.tx), retry), proof)
    assert.throws(() => call('review', at, hex(changed.tx)), /second leaf reserved/)
    assert.deepEqual(readFileSync(file), reserved)
    const transaction = pay.execution(proof)
    assert.equal((await client.simulateContract(transaction)).result, true)
    const initial = await client.getBalance({ address: recipient })
    await mine(client.writeContract(transaction))
    assert.equal(await client.getBalance({ address: recipient }), initial + 1n)
    assert.equal(await nonce(), '1')
    assert.throws(() => call('review', '1', hex(pay.tx)), /wrong Safe nonce/)

    const held = payment(3n, 1n)
    const show = call('review', '1', hex(held.tx))
    const pending = held.execution(call('approve', '1', hex(held.tx), show))
    assert.equal((await client.simulateContract(pending)).result, true)
    const cancel = payment(0n, 1n, safe)
    const review = call('review', '1', hex(cancel.tx))
    assert.deepEqual(JSON.parse(review), { to: safe, value: '0', nonce: 1, second: true, cancel: true, repeat: false })
    const cancelled = cancel.execution(call('approve', '1', hex(cancel.tx), review))
    assert.equal((await client.simulateContract(cancelled)).result, true)
    await mine(client.writeContract(cancelled))
    assert.equal(await nonce(), '2')
    assert.equal(await client.getBalance({ address: recipient }), initial + 1n)
    assert.equal(readFileSync(file).length, 32 + 3 * 40)
    await assert.rejects(client.simulateContract(pending), /InvalidProof|0x09bde339/)
    unlinkSync(file)
    assert.throws(() => call('bind'), /AlreadyExists/)
    assert.throws(() => call('review', '1', hex(cancel.tx)), /NotFound/)
    return { chainId: 31337, safe, hostOnly: true, paymentWei: '1', exactRetry: true, cancellation: true, finalNonce: '2' }
  },
})
assert.equal(result?.finalNonce, '2')
writeFileSync(summary, JSON.stringify(result) + '\n')
console.log(result)
