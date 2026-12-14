// After a forgotten password's delete (screens/lock.tsx, Unlock): the deleted record's owner and
// slot, for the setup that follows (screens/setup.tsx). The owner the admin key gives is compared
// with it, and once this browser is paired again with the same owner, the old key's slot is next
// (screens/lock.tsx, AgainDone). The routes carry them; the extension also keeps them in its
// storage.session, per database as the lock's reason is, so that a closed side panel doesn't lose
// them and the browser's end does. Nothing persistent. The web app has no storage.session: there
// the routes alone carry them.

import { isAddress, isAddressEqual } from 'viem'
import { ext } from './extension'

export interface AgainNote {
  owner: string
  slot: number
  at: number
}

const area = (): any => ext()?.storage?.session
const nameOf = (db: IDBDatabase) => `winterlock-again:${db.name}`

/** Kept at the delete: the deleted record's owner and the slot its key is in. */
export async function noteAgain(db: IDBDatabase, owner: string, slot: number): Promise<void> {
  // Save the comparison before deleting the original record. Abort a reset if
  // the extension cannot keep the signer across a panel close.
  try {
    await area()?.set({ [nameOf(db)]: { owner, slot, at: Date.now() } satisfies AgainNote })
  } catch {
    throw new Error('Cannot save the previous signer for recovery. Your keys have not been deleted.')
  }
}

/** The note the delete kept in this browser session, if any. */
export async function againNote(db: IDBDatabase, strict = false): Promise<AgainNote | null> {
  const s = area()
  if (!s) return null
  try {
    const n = (await s.get([nameOf(db)]))?.[nameOf(db)]
    if (n == null) return null
    if (!isAddress(n.owner, { strict: false }) || !Number.isInteger(n.slot) || n.slot < 1 || n.slot > 3) throw new Error('Invalid recovery record.')
    return n
  } catch {
    if (strict) throw new Error('Cannot check the previous signer. Reopen Winterlock and retry recovery.')
    return null
  }
}

/** Done with: the old key's slot was shown after the pairing, or isn't to be. */
export async function clearAgain(db: IDBDatabase): Promise<void> {
  await area()
    ?.remove([nameOf(db)])
    .catch(() => {})
}

/** Check both sources. A route or a pending setup cannot override the session's signer. */
export async function requireRecoveryOwner(db: IDBDatabase, owner: string, expected?: string): Promise<void> {
  const note = await againNote(db, true)
  for (const address of [expected, note?.owner]) {
    if (address && !isAddressEqual(owner as `0x${string}`, address as `0x${string}`))
      throw new Error('This signer differs from the one you had before the reset. Check your key version and try again.')
  }
}
