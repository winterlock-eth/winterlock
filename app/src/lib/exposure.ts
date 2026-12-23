// The last exposure check of a Safe in the member's list, as the menu's "This Safe" shows it (Max,
// Q401): what the check answered, when, and of which signers. It is kept in the Safe's own entry of
// the list (lib/safe-list.ts), a network each, so it goes with the Safe and with the wallet. The
// check runs only where the member asks for it (screens/check.tsx), or while a Safe is added
// (screens/join.tsx).
//
// An answer reads as current only on the day it was given and only while the Safe, as read now, has
// the signers, the threshold and the modules it was given for. Else it is old and its words say so:
// "Was protected", never "Protected".

import { type Address, isAddressEqual } from 'viem'
import type { SafeSigners, Verdict } from './safe-check'

export interface ExposureAnswer {
  at: number
  verdict: Verdict['kind']
  threshold: number
  owners: Address[]
  modules: number
}

/** The Safe as its screen reads it now: `modules` undefined while they aren't read. */
export interface SafeNow {
  threshold: number
  owners: readonly Address[]
  modules?: number
}

export const answerOf = (r: SafeSigners, at = Date.now()): ExposureAnswer => ({
  at,
  verdict: r.verdict.kind,
  threshold: r.threshold,
  owners: r.signers.map((s) => s.address),
  modules: r.modules,
})

/** Every status, one line each in the menu at 320 px. */
export const EXPOSURE_TEXTS = {
  none: 'Not checked yet',
  is: { protected: 'Protected', 'not-protected': 'Not protected', 'cannot-tell': 'Can’t tell' } satisfies Record<Verdict['kind'], string>,
  was: { protected: 'Was protected', 'not-protected': 'Not protected', 'cannot-tell': 'Can’t tell' } satisfies Record<Verdict['kind'], string>,
  changed: (when: string) => `Safe changed since ${when}`,
}

/** "14:05" today, "Dec 20" before, with its year where that is another. */
function whenOf(at: number, now: number): string {
  const [d, n] = [new Date(at), new Date(now)]
  if (d.toDateString() === n.toDateString()) return d.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
  return d.toLocaleDateString([], { month: 'short', day: 'numeric', ...(d.getFullYear() === n.getFullYear() ? {} : { year: 'numeric' }) })
}

const sameSafe = (a: ExposureAnswer, s: SafeNow) =>
  a.threshold === s.threshold && a.owners.length === s.owners.length && a.owners.every((o) => s.owners.some((p) => isAddressEqual(o, p))) && (s.modules === undefined || s.modules === a.modules)

/** The status of the answer kept (`a`): its state, whether it is old, and its line. `safe`: the Safe
 * as read now, null while it isn't or couldn't be read, when no answer is current. */
export function exposureStatus(a: ExposureAnswer | undefined, safe: SafeNow | null, now = Date.now()): { state: 'none' | 'protected' | 'danger' | 'unknown'; old: boolean; text: string } {
  if (!a) return { state: 'none', old: false, text: EXPOSURE_TEXTS.none }
  const when = whenOf(a.at, now)
  if (safe && !sameSafe(a, safe)) return { state: 'unknown', old: true, text: EXPOSURE_TEXTS.changed(when) }
  const old = !safe || safe.modules === undefined || a.at > now || new Date(a.at).toDateString() !== new Date(now).toDateString()
  const state = a.verdict === 'not-protected' ? 'danger' : a.verdict === 'protected' && !old ? 'protected' : 'unknown'
  return { state, old, text: `${EXPOSURE_TEXTS[old ? 'was' : 'is'][a.verdict]} · ${when}` }
}
