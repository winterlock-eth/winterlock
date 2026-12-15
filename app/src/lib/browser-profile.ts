// No migration between key stores. Refuse an incompatible profile before
// opening a vault, and again before committing new credentials.
import type { WalletRoute } from './wallet-route'
import { PHONE_PROFILE } from './sealed'
import { get } from './db'

export const browserWallet = import.meta.env.DEV && typeof __LOCAL_SAFE_PINS__ !== 'undefined' && !!__LOCAL_SAFE_PINS__

function hasRecords(db: IDBDatabase, store: string) {
  return new Promise<boolean>((resolve, reject) => {
    const req = db.transaction(store).objectStore(store).count()
    req.onsuccess = () => resolve(req.result > 0)
    req.onerror = () => reject(req.error)
  })
}

export async function assertWalletProfile(db: IDBDatabase, mode: WalletRoute | 'phone' = 'ordinary') {
  const [keys, phone, device, trees, ...other] = await Promise.all([
    get<{ sealed?: unknown }>(db, 'settings', 'flat-owner.v1'),
    get<{ sealed?: unknown }>(db, 'settings', PHONE_PROFILE),
    hasRecords(db, 'device'),
    hasRecords(db, 'trees'),
    get(db, 'settings', 'adminSetup'),
    mode === 'guardian' ? undefined : get(db, 'settings', 'flat-guardian.v1'),
    mode === 'chains' ? undefined : get(db, 'settings', 'flat-chains.v1'),
  ])
  if (keys !== undefined && (!keys?.sealed || 'value' in keys)) throw new Error('Invalid local device seal.')
  if (phone && (!phone.sealed || 'value' in phone)) throw new Error('Invalid phone profile seal.')
  if ((phone && mode !== 'phone') || (keys && mode === 'phone'))
    throw new Error('Use a separate profile for the Android Signer.')
  if (keys && (mode === 'chains' || mode === 'guardian')) throw new Error('Use a separate profile for this signer.')
  if (device || trees || other.some(record => record !== undefined))
    throw new Error('This profile contains a different signing setup. Use a fresh browser profile for the local wallet.')
}
