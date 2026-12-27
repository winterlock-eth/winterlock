// The wallet's client and the board's own Rust, over the frames that a cable would carry. What the
// chain takes of it is in flat-phone-core.test.ts.
import { readFileSync } from 'node:fs'
import { type Hex, hexToBytes, keccak256, zeroHash } from 'viem'
import { describe, expect, it } from 'vitest'
import { BoardError } from '../src/board/client'
import { type ManagementAsk, type SignerAsk, type SignerRequest, checkReply, pairingRequests, signerRequest, signerStatements } from '../src/lib/signer-request'
import { directCore, wasm } from './flat-helpers'
import { paymentKey, phoneReply, readRequest } from './signer-phone'
import { BOARD_BUILT, BOARD_REQUIRED, VirtualBoard, boardReady } from './virtual-board'

const core = directCore()
const vectors: { accepted: { name: string; request: Hex }[] } =
  JSON.parse(readFileSync(new URL('../../android/rust/fixtures/signer_requests.json', import.meta.url), 'utf8'))
const L = 'leanSphincs160' as const

/** A request of the shared vectors, changed, with a deadline that hasn't passed. */
function named(name: string, change: object = {}) {
  const found = vectors.accepted.find(v => v.name === name)
  if (!found) throw new Error(`no vector: ${name}`)
  const ask = readRequest(found.request, keccak256('0x01'))
  return { ...ask, ...('deadline' in ask && { deadline: BigInt(Math.floor(Date.now() / 1000)) + 3_600n }), ...change } as SignerAsk
}
const enrolment = (change: object = {}) => signerRequest(named('payment key of a device without the words on 11155111', change))

/** What an approved request gives. */
async function approved(board: VirtualBoard, request: SignerRequest) {
  const reply = board.client.reply(request)
  await Promise.resolve()
  const pages = board.approve()
  return { reply: await reply, pages }
}
const failure = async (p: Promise<unknown>) => {
  const e = await p.then(() => { throw new Error('it answered') }, (e: unknown) => e)
  if (!(e instanceof BoardError)) throw e
  return [e.code, e.message]
}

describe.skipIf(!BOARD_REQUIRED && !BOARD_BUILT)('the board on a cable', () => {
  it('is set up, makes a key, and gives the same one after a restart', async () => {
    const board = new VirtualBoard()
    await board.client.connect()
    expect(await board.client.status()).toMatchObject({ state: 'blank', busy: false, slots: 4, keys: [], testHooks: false })
    expect(await failure(board.client.reply(enrolment()))).toEqual([6, 'The board isn’t set up yet: choose a PIN on it first.'])
    const done = board.client.setup()
    expect((await board.client.status()).busy).toBe(true)
    board.choosePin()
    await done
    board.leave()
    expect(await board.client.status()).toMatchObject({ state: 'unlocked', busy: false, keys: [] })

    // Its key and the proof of it, checked as a phone's reply is.
    const request = enrolment()
    const { reply } = await approved(board, request)
    const { material, proofs } = await checkReply(core, request, reply)
    expect(proofs.map(p => [p.op, (p.proof.length - 2) / 2])).toEqual([[2, 6_812]])
    const { keys } = await board.client.status()
    expect(keys).toMatchObject([{ material, signatures: 1 }])
    expect(proofs[0].proof.startsWith(keys[0].publicKey)).toBe(true)

    // The words that a person compares, on the board and in the wallet.
    const words = await core.call<string>('flatL160CheckCode', { material: hexToBytes(material!) })
    expect(words.split(' ')).toHaveLength(8)
    expect(board.screen[0]).toMatch(/^Key check code/)
    expect(board.screen.join(' ').match(/[a-z]{3,}/g)).toEqual(expect.arrayContaining(words.split(' ')))

    // Locked after a restart, with its keys in the status. The same request finds the same key.
    board.start()
    expect(await board.client.status()).toMatchObject({ state: 'locked', keys })
    expect(await failure(board.client.reply(request))).toEqual([5, 'The board is locked: enter your PIN on the board.'])
    board.pin()
    expect((await approved(board, request)).reply).toEqual(reply)
    expect((await board.client.status()).keys).toEqual(keys)
  })

  it.each([false, true])('takes one place and one deadline for both requests (in place of older keys: %s)', async retire => {
    const manager = paymentKey(wasm, 1)
    const { kind: _, ...place } = named('payment key of a device without the words, after a retirement', {
      profile: L, signer: { profile: 'leanSphincsF', material: manager.public },
    }) as ManagementAsk & { kind: 'enrol' }
    const { enrol, grant } = pairingRequests({
      ...place, profile: L, retire, allow: true,
      head: retire ? { digest: keccak256('0x01'), epoch: place.head.epoch - 1n, writes: 1n } : place.head,
    })
    const board = await boardReady()
    const { material, proofs: [possession] } = await checkReply(core, enrol(), (await approved(board, enrol())).reply)
    const granted = grant(material!)
    const signers = retire ? [manager, manager, manager] : [manager, manager]
    const { proofs } = await checkReply(core, granted, await phoneReply(core, granted, signers, material))
    expect(proofs.map(p => p.op)).toEqual(retire ? [1, 3, 0] : [1, 0])
    // The two agree on the key and its place: a phone that made this key would prove the same.
    const own = signerRequest({ ...place, kind: 'grant', holder: 'phone', profile: L, material: zeroHash, retire: false })
    expect((await signerStatements(core, own, material)).map(p => p.digest)).toEqual([proofs[0].digest, possession.digest])
  })

  it('says why it signs nothing', async () => {
    const board = await boardReady()
    const ask = (name: string) => failure(board.client.reply(signerRequest(named(name))))
    expect(await ask('ETH payment')).toEqual([10, 'The board says: This board doesn\'t hold the payment key for that Safe.'])
    expect((await ask('typed data'))[0]).toBe(10)
    expect(await ask('payment key of type 1 of a device without the words')).toEqual([10, 'The board says: This board only makes keys of the type leanSPHINCS:160-v1.'])
    // what the wallet's words sign
    expect((await ask('rotate the manager'))[0]).toBe(10)
    await expect(board.client.reply({ ...enrolment(), bytes: `0x${'00'.repeat(16_385)}` })).rejects.toThrow('too long for the board')

    // A person's no, another request meanwhile, and the wallet's own cancellation.
    const no = failure(board.client.reply(enrolment()))
    await Promise.resolve()
    const busy = [4, 'Finish what the board’s screen shows first, then try again.']
    expect(await failure(board.client.reply(enrolment()))).toEqual(busy)
    board.press('left')
    expect(await no).toEqual([8, 'Rejected on the board: nothing was signed.'])
    board.leave()
    const stop = new AbortController()
    const cancelled = failure(board.client.reply(enrolment(), { signal: stop.signal }))
    await Promise.resolve()
    stop.abort()
    expect(await cancelled).toEqual([9, 'Cancelled: the board signed nothing.'])
    // The board says so too, and takes no other request until the person has read it.
    expect((await board.client.status()).busy).toBe(true)
    expect(await failure(board.client.reply(enrolment()))).toEqual(busy)
    board.leave()
    expect(await failure(board.client.reply(enrolment(), { timeoutMs: 20 }))).toEqual([9, 'Cancelled: the board signed nothing.'])
    board.leave()
    expect(await board.client.status()).toMatchObject({ busy: false, keys: [] })
    expect(board.client.busy).toBe(false)
  })

  it('ends a request whose answer was lost, and gets it by asking again', async () => {
    const board = await boardReady()
    const request = enrolment()
    board.passes = frame => frame[5] !== 0x90
    const stop = new AbortController()
    const lost = failure(board.client.reply(request, { signal: stop.signal }))
    await Promise.resolve()
    board.approve()
    stop.abort()
    expect(await lost).toEqual(['lost', 'The board’s answer didn’t arrive. Finish on the board, then try again: it gives the same answer once more.'])
    board.passes = () => true
    board.leave()
    const { material } = await checkReply(core, request, (await approved(board, request)).reply)
    expect((await board.client.status()).keys).toMatchObject([{ material, signatures: 1 }])
  })

  it('drops what it did when it restarts', async () => {
    const board = await boardReady()
    const waiting = failure(board.client.reply(enrolment()))
    await Promise.resolve()
    board.start()
    expect((await waiting)[0]).toBe('restarted')
  })
})
