// One request to the offline signer phone at a time: its code shows, the reply is read by the
// camera, and only a reply whose every proof holds comes back (signer-request.ts). Nothing is
// submitted here, and a cancelled exchange leaves nothing behind.
import { type Hex, hexToBytes } from 'viem'
import type * as AdminWasm from '../wasm/admin.js'
import { adminWasm } from './admin'
import { type Core, Refused } from './keylog'
import { assertUnlocked } from './sealed'
import { type SignerReply, type SignerRequest, checkReply, readReply } from './signer-request'

/** Shows a request's code and waits for its reply. The dialog (screens/signer-exchange.tsx). */
type Exchange = (ask: PhoneAsk) => Promise<SignerReply>
export const exchanges = new WeakMap<IDBDatabase, Exchange>()

/** The user closed the exchange, or left its screen. A review that says so keeps its hold: the same
 * review asks for the same bytes, which the phone signs again without a warning. */
export const PHONE_CLOSED = 'Phone request cancelled. Nothing submitted.'
export class PhoneCancelled extends Refused {
  constructor() { super(PHONE_CLOSED) }
}

/** The transactions whose codes this open wallet has shown, by Safe and nonce. The phone warns when
 * it approved another at the same nonce, and the wallet can't know whether it did. */
const shown = new WeakMap<IDBDatabase, Map<string, Set<Hex>>>()

/** Held in every window of this browser while a code shows. */
const ASKING = 'winterlock-phone-ask'

/** Refuse a signature another window would keep waiting for as long as its phone request is open. */
export async function refuseWhilePhoneAsks() {
  if ((await navigator.locks.query()).held?.some(l => l.name === ASKING)) throw new Refused('Finish the open phone request first.')
}

export interface CodeProgress { have: number; of: number; done: boolean }

/** A request as its codes, and the reply as far as it is in. */
export class PhoneAsk {
  private code: AdminWasm.RequestCode
  private answer: AdminWasm.Answer
  private reply?: Uint8Array

  /** `another`: a different transaction at this nonce was shown before, so the phone may warn.
   * `note`: what else the phone may ask about, beside the code. */
  constructor(private wasm: Pick<typeof AdminWasm, 'RequestCode' | 'Answer'>, private core: Core, readonly request: SignerRequest, readonly another = false, readonly note?: string) {
    this.code = new wasm.RequestCode(hexToBytes(request.bytes))
    this.answer = new wasm.Answer()
  }

  /** The next code to show. */
  next(): string {
    return this.code.next()
  }

  /** Takes one scanned code. Throws for a code of another kind, and a Refused for a whole reply that
   * isn't to this request; the next code then starts afresh. */
  take(text: string): CodeProgress {
    const progress: CodeProgress = JSON.parse(this.answer.take(text))
    if (progress.done) {
      const bytes = this.answer.bytes()
      this.restart()
      try {
        readReply(this.request, bytes)
      } catch (e) {
        throw new Refused((e as Error).message)
      }
      this.reply = bytes
    }
    return progress
  }

  /** The reply, once every proof holds. */
  async check(): Promise<SignerReply> {
    if (!this.reply) throw new Error('The phone’s reply isn’t in yet.')
    const bytes = this.reply
    this.reply = undefined
    return checkReply(this.core, this.request, bytes)
  }

  private restart() {
    this.answer.free()
    this.answer = new this.wasm.Answer()
  }

  free() {
    this.code.free()
    this.answer.free()
  }
}

/** Ask the phone. The wallet must be unlocked before and after. `payment`: a transaction's Safe and
 * nonce, and whether it `cancels` one that was signed already. `note`: shown beside the code. */
export async function askPhone(env: { db: IDBDatabase; core: Core }, request: SignerRequest, payment?: { at: string; cancels: boolean }, note?: string): Promise<SignerReply> {
  assertUnlocked(env.db)
  const exchange = exchanges.get(env.db)
  if (!exchange) throw new Refused('Open and unlock the wallet to scan the phone’s reply.')
  const seen = new Set(payment && shown.get(env.db)?.get(payment.at))
  const another = !!payment?.cancels || [...seen].some(hash => hash !== request.hash)
  const ask = new PhoneAsk(await adminWasm(), env.core, request, another, note)
  try {
    assertUnlocked(env.db)
    const reply = await navigator.locks.request(ASKING, () => {
      const reply = exchange(ask)
      if (payment) shown.set(env.db, (shown.get(env.db) ?? new Map<string, Set<Hex>>()).set(payment.at, seen.add(request.hash)))
      return reply
    })
    assertUnlocked(env.db)
    return reply
  } finally {
    ask.free()
  }
}
