// Expose only the already-signed Safe call to the disposable browser test.
// Simulate exactly these bytes before and after the group changes.
import type { Hex } from 'viem'
import { openDb, setting } from '../src/lib/db'
import { type SafeTxJson } from '../src/lib/relayer'
import { execCalldata, fromService } from '../src/lib/safe'
import { unlock } from '../src/lib/vault'

export async function heldCall(password: string) {
  const db = await openDb()
  try {
    await unlock(db, password)
    type Approval = { safeTx: SafeTxJson; signatures: Hex }
    const keys = await setting<{ tree?: { held?: Approval } }>(db, 'flat-owner.v1')
    const held = keys?.tree?.held
    if (!held) throw new Error('Missing local approval')
    return execCalldata(fromService(held.safeTx), held.signatures)
  } finally {
    db.close()
  }
}
