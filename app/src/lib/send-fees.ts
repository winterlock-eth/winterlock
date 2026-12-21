// Send's fee options (screens/send.tsx, FeeOptions and LowGasChoice; design/components.css, 50,
// "Fee options"), as a host gives them for a review (lib/send-port.ts, SendPort.fees): the most
// paid at each speed and its rough wait, a tip in steps that raises the priority fee, and where the
// network has one, sending when gas is low, a check box of its own under the fee. The
// review shows the choice in its fee line and "Total at most"; what is signed stays the host's
// review.

import { shownAs } from './account-networks'

/** How fast a payment goes out. */
export type FeeSpeed = 'low' | 'normal' | 'high'

/** The speeds, slowest first, as the options list them. */
export const SPEEDS: FeeSpeed[] = ['low', 'normal', 'high']

/** When gas is low: `total`, the most paid then, in the review's fee coin. */
export interface LowGas {
  total: bigint
}

/** A host's fee options for one review, each total in the review's fee coin: each speed's most
 * paid and its rough wait in seconds (`normal` is the review's own fee); a tip step, the priority
 * fee it adds in gwei and what it adds to the most paid, `most` steps at most; when gas is low,
 * null where the network has none. */
export interface SendFees {
  speeds: Record<FeeSpeed, { total: bigint; wait: number }>
  tip: { gwei: number; total: bigint; most: number }
  lowGas: LowGas | null
}

/** What the options are set to: a speed and the tip's steps, and whether it waits until gas is
 * low, which stands in their place while it is checked. */
export interface FeeChoice {
  speed: FeeSpeed
  tips: number
  lowGas: boolean
}

/** Where the options start: Normal, no tip, sent at once. */
export const NORMAL: FeeChoice = { speed: 'normal', tips: 0, lowGas: false }

/** Whether `chain` offers sending when gas is low: Ethereum alone, as the build names it. */
export const lowGasOn = (chain: number): boolean => shownAs(chain) === 1

/** The most paid for `choice`: its speed's, and each tip step's; when gas is low, the window's,
 * with no tip. */
export function feeFor(fees: SendFees, choice: FeeChoice): bigint {
  if (choice.lowGas && fees.lowGas) return fees.lowGas.total
  return fees.speeds[choice.speed].total + fees.tip.total * BigInt(choice.tips)
}

/** Words for the options. */
export const FEE_TEXTS = {
  title: 'Fee options',
  speed: 'Speed',
  speeds: { low: 'Low', normal: 'Normal', high: 'High' } as Record<FeeSpeed, string>,
  tip: 'Tip',
  tipNone: 'Raises the priority fee to go out sooner.',
  tipOf: (gwei: number) => `+${gwei} gwei to the priority fee`,
  tipMore: '+ tip',
  tipLess: 'Less tip',
  tipFee: 'Fee at most',
  lowGas: 'Send when gas is low',
  lowGasNote: 'It waits until gas is low, for up to 7 days. The signed payment has no end date: anyone can still send it until you cancel it, which costs a fee.',
}

/** A rough wait: "about 15 s", "about 1 min", "about 2 h". */
export function waitWords(seconds: number): string {
  if (seconds < 60) return `about ${Math.max(1, Math.round(seconds))} s`
  if (seconds < 3600) return `about ${Math.round(seconds / 60)} min`
  return `about ${Math.round(seconds / 3600)} h`
}

/** The priority fee `tips` steps add, in gwei. */
export const tipGwei = (fees: SendFees, tips: number): number => Number((fees.tip.gwei * tips).toFixed(3))

/** The closed fold's words: the choice, "Normal", "High, +1 gwei tip", or "When gas is low" while
 * that is checked. */
export function choiceWords(fees: SendFees, choice: FeeChoice): string {
  if (choice.lowGas) return 'When gas is low'
  const speed = FEE_TEXTS.speeds[choice.speed]
  return choice.tips ? `${speed}, +${tipGwei(fees, choice.tips)} gwei tip` : speed
}
