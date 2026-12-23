import { useEffect, useState } from 'preact/hooks'
import { RESTORE_ROUTE, setupAt } from './side-doors'

/** Only a development server with a configured local relayer changes the
 * welcome screen. The explicit /flat route still works for direct local tests. */
export const localOnboarding = () => import.meta.env.DEV && !!import.meta.env.VITE_FLAT_RELAYER?.trim()

/** Check only the presence of the encrypted setting, even while locked. A
 * password alone can also mean the user backed out before creating a wallet. */
export function hasLocalWallet(db: IDBDatabase): Promise<boolean> {
  return new Promise((resolve, reject) => {
    const req = db.transaction('settings').objectStore('settings').getKey('flat-owner.v1')
    req.onsuccess = () => resolve(req.result !== undefined)
    req.onerror = () => reject(req.error)
  })
}

export function useLocalWallet(db: IDBDatabase) {
  const [status, setStatus] = useState<'pending' | 'open' | 'create' | 'error'>('pending')
  useEffect(() => {
    let active = true
    hasLocalWallet(db).then(
      exists => active && setStatus(exists ? 'open' : 'create'),
      () => active && setStatus('error'),
    )
    return () => { active = false }
  }, [db])
  return status
}

/** The routes that ask for the password first: the setups, the welcome's doors' too (side-doors.tsx,
 * setupAt; browser-wallet.tsx), the way back from the recovery words, Android Signer's pairing and the local wallet's. */
export const passwordFirst = (path: string) => import.meta.env.DEV &&
  (['/setup/start/create', '/setup/start/phone', '/flat', '/flat/chains', '/flat/guardian'].includes(path) || path === RESTORE_ROUTE || setupAt(path) !== null)
