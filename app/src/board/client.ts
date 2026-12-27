// The app's side of the board's USB link (hardware/board-signer/PROTOCOL.md). It carries the
// signer's requests and replies (docs/signer-protocol.md) and knows nothing of what they say:
// lib/signer-request.ts encodes a request and checks its reply.
//
// SETUP, SIGN and ENROL wait for a person at the board, then for the chip: some seconds for a
// signature, about half a minute for a key. An AbortSignal, or WAIT_MS, sends CANCEL. Once the
// person has approved, the board finishes and answers with its result, cancelled or not. After each
// of them the board is busy until the person has left what it shows, a cancellation too.
//
// While the board computes it doesn't read the port, and bytes sent then may be lost: the short
// requests (STATUS, CANCEL) are asked again after a timeout.

import { type Hex, bytesToHex, concatBytes, hexToBytes, keccak256 } from 'viem'
import { KINDS, type SignerRequest } from '../lib/signer-request'
import { Deframer, type Frame, MAX_PAYLOAD, Reader, T, encode } from './frame'
import type { Transport } from './transport'

/** The board's error codes that a caller tells apart. */
export const CODE = { BUSY: 4, LOCKED: 5, NOT_SET_UP: 6, ALREADY_SET_UP: 7, REJECTED: 8, CANCELLED: 9, REFUSED: 10, FULL: 12, DAMAGED: 13, OTHER_DATA: 14 } as const

/** Where a request failed: the board's error code, its protocol level, or the link. `lost`: the
 * board has no such request any more, and its answer didn't arrive. The same request sent again
 * gets the same answer. */
export type Failure = number | 'level' | 'timeout' | 'disconnected' | 'restarted' | 'lost'

export class BoardError extends Error {
  constructor(readonly code: Failure, readonly text: string) {
    super(BoardError.say(code, text))
  }

  static say(code: Failure, text: string): string {
    switch (code) {
      case CODE.BUSY: return 'Finish what the board’s screen shows first, then try again.'
      case CODE.LOCKED: return 'The board is locked: enter your PIN on the board.'
      case CODE.NOT_SET_UP: return 'The board isn’t set up yet: choose a PIN on it first.'
      case CODE.REJECTED: return 'Rejected on the board: nothing was signed.'
      case CODE.CANCELLED: return 'Cancelled: the board signed nothing.'
      case 'level': return text
      case 'timeout': return `The board doesn’t answer (${text}). Check the cable, or restart the board.`
      case 'disconnected': return `The board’s link closed (${text}).`
      case 'restarted': return 'The board restarted: whatever it was doing was dropped. Enter the PIN on the board, then try again.'
      case 'lost': return 'The board’s answer didn’t arrive. Finish on the board, then try again: it gives the same answer once more.'
      default: return `The board says: ${text}`
    }
  }
}

/** The protocol level this client speaks. The messages of another level are not its own. */
export const LEVEL = 8
/** How long a request may wait for a person and the chip before it is cancelled. */
export const WAIT_MS = 15 * 60_000
const KEY_BYTES = 40

const STATES = ['blank', 'locked', 'unlocked', 'damaged', 'other data', 'erase failed'] as const

export interface BoardKey {
  /** the key's public half, 40 bytes, and its hash: the material that a member stores */
  publicKey: Hex
  material: Hex
  /** the digests it has signed, and how many it may */
  signatures: number
  limit: number
}

export interface BoardStatus {
  version: string
  state: typeof STATES[number]
  /** it would take no request now: a setup waits, or an unlocked board shows another screen than its
   * home screen, such as a request, its result or a key's check code */
  busy: boolean
  /** bytes of the storage in use, and its size */
  used: number
  size: number
  /** how many keys the board can hold, and those it holds; a locked board shows them too */
  slots: number
  keys: BoardKey[]
  /** a test build, whose buttons the computer can press */
  testHooks: boolean
}

export function parseStatus(bytes: Uint8Array): BoardStatus {
  const r = new Reader(bytes)
  const level = r.u8()
  if (level !== LEVEL) {
    throw new BoardError('level', level < LEVEL
      ? `This board’s firmware is too old for this version of Winterlock (level ${level}, not ${LEVEL}). Update the board.`
      : `This board’s firmware is newer than this version of Winterlock (level ${level}, not ${LEVEL}). Update Winterlock.`)
  }
  const version = r.text()
  const state = STATES[r.u8()]
  const busy = r.u8()
  const [used, size, slots, count] = [r.u32(), r.u32(), r.u8(), r.u8()]
  if (!state || busy > 1 || count > slots) throw new Error('The board’s status can’t be read.')
  const keys = Array.from({ length: count }, () => {
    const publicKey = bytesToHex(r.take(KEY_BYTES))
    return { publicKey, material: keccak256(publicKey), signatures: r.u32(), limit: r.u32() }
  })
  r.end()
  return { version, state, busy: busy === 1, used, size, slots, keys, testHooks: version.startsWith('WINTERLOCK-TEST-HOOKS ') }
}

function parseError(bytes: Uint8Array) {
  const r = new Reader(bytes)
  const error = { code: r.u8(), text: r.text() }
  r.end()
  return error
}

/** A request that waits for a person: how to give it up. */
export interface Waiting { signal?: AbortSignal; timeoutMs?: number }

interface Pending {
  type: number
  answer: number
  resolve(f: Frame): void
  reject(e: Error): void
}

type Listener<A> = (a: A) => void

export class BoardClient {
  private d = new Deframer()
  private pending = new Map<number, Pending>()
  private nextId = 1
  private quiet: ReturnType<typeof setTimeout> | undefined
  private open = false
  private booted = new Set<Listener<BoardStatus>>()
  private closedL = new Set<Listener<string>>()
  /** Frames that answered no request of this client (another client's, or late ones). */
  strays = 0

  constructor(readonly transport: Transport) {}

  async connect() {
    await this.transport.open({ data: (b) => this.data(b), closed: (why) => this.closed(why) })
    this.open = true
  }

  get connected() {
    return this.open
  }

  /** A request of this client is waiting for its answer. */
  get busy() {
    return this.pending.size > 0
  }

  /** The bootloader's text and anything else that wasn't a frame, for diagnostics. */
  get noise() {
    return this.d.noise
  }

  onBooted(f: Listener<BoardStatus>) {
    this.booted.add(f)
    return () => this.booted.delete(f)
  }

  onClosed(f: Listener<string>) {
    this.closedL.add(f)
    return () => this.closedL.delete(f)
  }

  async close() {
    if (!this.open) return
    await this.transport.close()
    this.closed('closed by the app')
  }

  private closed(why: string) {
    if (!this.open) return
    this.open = false
    clearTimeout(this.quiet)
    for (const p of this.pending.values()) p.reject(new BoardError('disconnected', why))
    this.pending.clear()
    for (const f of this.closedL) f(why)
  }

  private data(b: Uint8Array) {
    this.d.push(b)
    this.drain()
  }

  private drain() {
    let f: Frame | null
    while ((f = this.d.next())) this.frame(f)
    clearTimeout(this.quiet)
    // a frame that started and stopped for 500 ms is given up (the Python client's pause)
    if (this.d.held())
      this.quiet = setTimeout(() => {
        const before = this.d.held()
        this.d.stalled()
        if (this.d.held() !== before) this.drain()
      }, 500)
  }

  private frame(f: Frame) {
    if (f.type === T.EV_BOOTED && f.id === 0) {
      // the board started again: whatever it was doing is gone
      for (const p of this.pending.values()) p.reject(new BoardError('restarted', ''))
      this.pending.clear()
      let s: BoardStatus
      try {
        s = parseStatus(f.payload)
      } catch {
        return
      }
      for (const l of this.booted) l(s)
      return
    }
    const p = this.pending.get(f.id)
    if (!p) {
      this.strays++
      return
    }
    this.pending.delete(f.id)
    if (f.type === T.A_ERROR) {
      let e = { code: 0, text: 'an error the app can’t read' }
      try {
        e = parseError(f.payload)
      } catch {
        /* keep the generic one */
      }
      p.reject(new BoardError(e.code, e.text))
    } else if (f.type !== p.answer) {
      p.reject(new Error(`the board answered request type ${p.type} with type ${f.type}`))
    } else p.resolve(f)
  }

  private id(): number {
    const id = this.nextId
    this.nextId = (this.nextId % 0xffff) + 1
    return id
  }

  /** Sends a request and waits for its answer. `late` is called if none came in time, or on the
   * signal; it ends the wait. */
  private async request(type: number, payload: Uint8Array, answer: number, timeoutMs: number, late: (id: number) => void, signal?: AbortSignal): Promise<Frame> {
    if (!this.open) throw new BoardError('disconnected', 'no board connected')
    signal?.throwIfAborted()
    const id = this.id()
    const onAbort = () => late(id)
    const response = new Promise<Frame>((resolve, reject) => this.pending.set(id, { type, answer, resolve, reject }))
    const timer = setTimeout(onAbort, timeoutMs)
    signal?.addEventListener('abort', onAbort, { once: true })
    try {
      const [, frame] = await Promise.all([this.transport.write(encode(type, id, payload)), response])
      return frame
    } finally {
      clearTimeout(timer)
      signal?.removeEventListener('abort', onAbort)
      this.pending.delete(id)
    }
  }

  private fail(id: number, e: BoardError) {
    this.pending.get(id)?.reject(e)
  }

  /** A request that waits for a person. Giving it up sends CANCEL until the board answers. The
   * board answers the request first, so one that is still open after that has lost its answer. */
  private async waiting(type: number, payload: Uint8Array, answer: number, { signal, timeoutMs = WAIT_MS }: Waiting): Promise<Uint8Array> {
    let given = false
    const giveUp = async (id: number) => {
      if (given) return
      given = true
      // a key takes the board about half a minute, and it doesn't read the port meanwhile
      for (let i = 0; i < 20 && this.pending.has(id); i++) {
        try {
          await this.cancel()
          return this.fail(id, new BoardError('lost', ''))
        } catch {
          /* the board missed it: again */
        }
      }
      this.fail(id, new BoardError('timeout', 'no answer to a cancellation'))
    }
    return (await this.request(type, payload, answer, timeoutMs, id => void giveUp(id), signal)).payload
  }

  /**
   * A short request: a timeout, and retries (each with a new id), after a timeout or after the
   * board restarted while it waited. Many ESP32 boards reset when their port opens, so the first
   * STATUS can meet BOOTED. Every short request only reads, or cancels, so asking again is safe.
   */
  private async short(type: number, answer: number, timeoutMs = 4000, tries = 3): Promise<Frame> {
    let last: unknown
    for (let i = 0; i < tries; i++) {
      try {
        return await this.request(type, new Uint8Array(), answer, timeoutMs, id => this.fail(id, new BoardError('timeout', `no answer in ${timeoutMs / 1000} s`)))
      } catch (e) {
        last = e
        if (!(e instanceof BoardError && (e.code === 'timeout' || e.code === 'restarted'))) throw e
      }
    }
    throw last
  }

  async status(): Promise<BoardStatus> {
    return parseStatus((await this.short(T.STATUS, T.A_STATUS)).payload)
  }

  /** Cancels whatever waits for the person at the board, if anything does. */
  async cancel(): Promise<void> {
    await this.short(T.CANCEL, T.A_DONE, 3000, 2)
  }

  /** Setup: the person chooses a PIN on the board. It has no words and no key yet. */
  async setup(w: Waiting = {}): Promise<void> {
    await this.waiting(T.SETUP, new Uint8Array(), T.A_DONE, w)
  }

  /** The board's reply to a request, once the person approved it. Check it with `checkReply`. The
   * request for a new key takes random bytes along, for a key that rests on both devices' chance. */
  async reply(request: SignerRequest, w: Waiting = {}): Promise<Uint8Array> {
    const bytes = hexToBytes(request.bytes)
    if (bytes.length > MAX_PAYLOAD) throw new Error('This request is too long for the board.')
    if (request.kind !== KINDS.enrol) return this.waiting(T.SIGN, bytes, T.A_REPLY, w)
    return this.waiting(T.ENROL, concatBytes([crypto.getRandomValues(new Uint8Array(32)), bytes]), T.A_REPLY, w)
  }
}
