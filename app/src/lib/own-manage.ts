// A management call from the person's own account (stage B of "send it myself"): the removal or
// the addition of a device's key, a shared Safe's payment key, a change of recovery words. Each is
// a call of the wallet's signer contract, signed by the manager's key for a deadline, and it does
// the same whoever sends it. A relayer usually sends it. Here the wallet's own flow runs as it
// does without a relayer, signs as usual, and where it would send, hands the call out instead
// (OwnCallReady): nothing here sends it. The person's own account sends it, through the site's
// sending page or from the copied text, and the flow, run again, finds it on the chain.
//
// It is the person's choice each time, never what the wallet does when the relayer fails. What
// is handed out can be sent by anyone who has it until its deadline.

import { type Address, type Hex, decodeFunctionData, hexToBytes, bytesToHex, parseAbi } from 'viem'
import { type Local, OWNER_ABI } from './flat-owner'
import { clockTime } from './flat-refusals'
import { MULTISEND } from './safe'

/** The call a management flow would send, handed out for the person's own account. */
export interface OwnCallOf { chain: number; to: Address; data: Hex }

/** Thrown where a flow run for the own account would send: it carries the call, and nothing was sent. */
export class OwnCallReady extends Error {
  constructor(readonly call: OwnCallOf) {
    super('This is ready for your own account to send.')
  }
}

/** Thrown where a flow that only looks at the chain (`ownLocal(local, true)`) would have to sign:
 * what was handed out is not on the chain, and nothing new is signed for it. `moved`: the wallet's
 * keys changed since it was signed, so what was handed out no longer counts, and more is left. */
export class OwnNotSent extends Error {
  constructor(readonly moved = false) {
    super(moved ? OWN_MANAGE_TEXTS.moved : OWN_MANAGE_TEXTS.notYet)
  }
}

/** `local` for the person's own account: no relayer is asked, and where the flow would send, the
 * call is handed out (OwnCallReady). `checkOnly`: the flow may read and may hand out again what it
 * has signed, and signs nothing new (mayOwnSign). */
export function ownLocal(local: Local, checkOnly = false): Local {
  return {
    ...local, relayer: undefined, own: checkOnly ? 'check' : 'send',
    send: async (to: Address, data: Hex, value = 0n) => {
      if (value) throw new Error('A management call carries no ETH.')
      throw new OwnCallReady({ chain: local.chain, to, data })
    },
  }
}

/** Before a flow signs for the own account: one that only looks at the chain stops here. */
export function mayOwnSign(local: Pick<Local, 'own'>, moved = false) {
  if (local.own === 'check') throw new OwnNotSent(moved)
}

const MULTISEND_ABI = parseAbi(['function multiSend(bytes transactions)'])

/** The calls packed in a multiSend's bytes: operation (1 byte), to (20), value (32), length (32), data. */
function parts(packed: Uint8Array): Hex[] {
  const out: Hex[] = []
  for (let at = 0; at < packed.length;) {
    if (at + 85 > packed.length) throw new Error('Unexpected batch.')
    const length = Number(BigInt(bytesToHex(packed.slice(at + 53, at + 85))))
    if (packed[at] !== 0 || at + 85 + length > packed.length) throw new Error('Unexpected batch.')
    out.push(bytesToHex(packed.slice(at + 85, at + 85 + length)))
    at += 85 + length
  }
  return out
}

/** Until when (seconds) the call's signatures count: the deadline its `edit` names, the earliest
 * of a batch's. A call that is none of these has no deadline the wallet can show: refused. */
export function ownCallDeadline(call: Pick<OwnCallOf, 'to' | 'data'>): bigint {
  const edits = call.to.toLowerCase() === MULTISEND.address.toLowerCase()
    ? parts(hexToBytes(decodeFunctionData({ abi: MULTISEND_ABI, data: call.data }).args[0]))
    : [call.data]
  const deadlines = edits.map((data) => {
    const { functionName, args } = decodeFunctionData({ abi: OWNER_ABI, data })
    if (functionName !== 'edit') throw new Error('Unexpected management call.')
    return (args as readonly unknown[])[3] as { deadline: bigint }
  }).map((signed) => signed.deadline)
  if (!deadlines.length) throw new Error('Unexpected batch.')
  return deadlines.reduce((a, b) => (a < b ? a : b))
}

/** "14:05", and how long that is from `now` (ms): for the fold's line about the time left. */
export function timeLeft(deadline: bigint, now: number): { over: boolean; at: string; left: string } {
  const seconds = Number(deadline) - Math.floor(now / 1000)
  const at = clockTime(new Date(Number(deadline) * 1000))
  const minutes = Math.floor(seconds / 60)
  return { over: seconds <= 0, at, left: minutes >= 2 ? `${minutes} minutes` : seconds >= 60 ? '1 minute' : `${Math.max(seconds, 0)} seconds` }
}

/** Words for a management call from the own account. */
export const OWN_MANAGE_TEXTS = {
  title: 'Send it yourself',
  /** `signed`: the signing is done already (a change of words) */
  note: (signed: boolean) => (signed
    ? 'An ordinary account of yours can send this in the relayer’s place, as you approved it. That account pays the network fee. The relayer is not asked.'
    : 'An ordinary account of yours can send this in the relayer’s place. It is signed as usual, and that account pays the network fee. The relayer is not asked.'),
  prepare: 'Sign and prepare it for my account',
  /** where the signing is done already (a change of words) */
  prepareSigned: 'Prepare it for my account',
  preparing: 'Preparing it for your account',
  how: (network: string) => `Send this from an account of yours on ${network} to the address below, with no ETH attached:`,
  to: 'To',
  data: (bytes: number) => `Data · ${bytes} bytes`,
  copyData: 'Copy the data',
  copyAll: 'Copy all as text',
  open: 'Open the sending page',
  until: (at: string, left: string) => `Valid until ${at}: ${left} left. Anyone who has this data can send it until then, also after you leave this screen. Only another change to your wallet’s keys that lands first ends it earlier.`,
  over: (at: string) => `It was valid until ${at}. That time is over: prepare it again.`,
  check: 'Check the chain',
  checking: 'Checking the chain',
  notYet: 'It isn’t on the chain yet.',
  moved: 'Your wallet’s keys changed since this was signed. Prepare what is left again.',
  /** a change of words: the fold of one network */
  on: (network: string) => `Send it yourself · ${network}`,
}
