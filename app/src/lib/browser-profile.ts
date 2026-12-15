// No migration between key stores. Refuse an incompatible profile before
// opening a vault, and again before committing new credentials.
import { get } from './db'

export const browserWallet = import.meta.env.DEV && typeof __LOCAL_SAFE_PINS__ !== 'undefined' && !!__LOCAL_SAFE_PINS__

export async function assertWalletProfile(db: IDBDatabase) {
  const [keys, ...other] = await Promise.all([
    get<{ sealed?: unknown }>(db, 'settings', 'flat-owner.v1'),
    get(db, 'device', 'this'),
    ...['adminSetup', 'flat-guardian.v1', 'flat-chains.v1'].map(key => get(db, 'settings', key)),
  ])
  if (keys !== undefined && (!keys?.sealed || 'value' in keys)) throw new Error('Invalid local device seal.')
  if (other.some(record => record !== undefined))
    throw new Error('This profile contains a different signing setup. Use a fresh browser profile for the local wallet.')
}
