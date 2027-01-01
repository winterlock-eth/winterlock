import { expect, it } from 'vitest'
import { deviceOps, flatManagerOps } from '../src/core/ops'
import { assertWalletProfile } from '../src/lib/browser-profile'
import { walletRoute } from '../src/lib/wallet-route'
import { freshDb, wasm } from './flat-helpers'

const rpc = 'http://127.0.0.1:8545'
const local = { DEV: true, VITE_FLAT_RPC: rpc }

it('keeps production, missing endpoints and retired setup links closed', () => {
  for (const path of ['/', '/settings', '/setup/start/create', '/setup/start/phone', '/flat', '/flat/chains', '/flat/guardian']) {
    for (const ordinary of [true, false]) {
      expect(walletRoute(path, { ...local, DEV: false }, ordinary)).toBeNull()
      expect(walletRoute(path, { DEV: true }, ordinary)).toBeNull()
      expect(walletRoute(path, { ...local, VITE_FLAT_RPC: 'https://example.org' }, ordinary)).toBeNull()
      expect(walletRoute(path, { ...local, VITE_FLAT_RELAYER: 'http://user@127.0.0.1' }, ordinary)).toBeNull()
    }
  }
  // (the welcome's doors open /setup/start/safe again: test/wallet-shell.test.ts)
  for (const path of ['/owner', '/slot/1', '/setup/key', '/setup/words', '/setup/pair', '/join', '/dapp', '/admin-key/move']) {
    expect(walletRoute(path, local, true)).toBeNull()
    expect(walletRoute(path, local, false)).toBeNull()
  }
})

it('requires explicit, separate entry points for the wallet and guardian', () => {
  expect(walletRoute('/setup/start/create', local, true)).toBe('ordinary')
  expect(walletRoute('/setup/start/phone', local, true)).toBe('ordinary')
  expect(walletRoute('/setup/start/phone', local, false)).toBeNull()
  expect(walletRoute('/setup/start/phone', { ...local, VITE_FLAT_RELAYER: rpc }, true)).toBeNull()
  expect(walletRoute('/flat', local, true)).toBeNull()
  expect(walletRoute('/flat', local, false)).toBe('fixture')
  expect(walletRoute('/flat/chains', local, false)).toBeNull()
  expect(walletRoute('/flat/chains', { ...local, VITE_FLAT_SECOND_RPC: 'http://127.0.0.1:8546' }, false)).toBe('chains')
  expect(walletRoute('/flat/guardian', local, false)).toBeNull()
  expect(walletRoute('/flat/guardian', { DEV: true, VITE_FLAT_GUARDIAN_MODE: '1' }, false)).toBe('guardian')
})

it('opens the local Safe’s token pages, Activity and Connected sites in the wallet, and no other Safe screen', () => {
  const safe = `/safe/31337/0x${'aB'.repeat(20)}`
  for (const tail of ['send', 'receive', 'activity', 'sites', 'token/native', `token/0x${'cD'.repeat(20)}`]) {
    expect(walletRoute(`${safe}/${tail}`, local, true)).toBe('ordinary')
    expect(walletRoute(`${safe}/${tail}`, local, false)).toBeNull()
    expect(walletRoute(`${safe}/${tail}`, { ...local, DEV: false }, true)).toBeNull()
  }
  for (const tail of ['', 'token', 'token/', 'token/0x12', 'token/eth', 'token/native/x', 'activity/', 'tx/0x00', 'owners', 'waiting', 'details', 'sites/', 'sites/x', 'batch'])
    expect(walletRoute(`${safe}/${tail}`, local, true)).toBeNull()
  expect(walletRoute(`/safe/11155111/0x${'ab'.repeat(20)}/activity`, local, true)).toBeNull()
})

it('keeps the production device and manager worker tables disjoint and flat-only', () => {
  expect(Object.keys(deviceOps(wasm)).sort()).toEqual([
    'forgetKeys', 'newDeviceKey', 'safeTxHash', 'statelessStep',
    'flatOperationDigest', 'flatOriginalVerify', 'flatOriginalKey', 'flatOriginalOperation', 'flatOriginalVote',
    'flatSignPossession', 'flatVoteDigest', 'flatSignVote', 'flatBuildTree', 'flatTreeUse', 'flatSignTree',
    'flatL160Key', 'flatL160Possession', 'flatL160Vote', 'flatL160Step', 'flatL160Verify', 'flatL160CheckCode',
  ].sort())
  expect(Object.keys(flatManagerOps(wasm)).sort()).toEqual([
    'forget', 'openFlatManager', 'flatSignConfigure', 'flatSignGrant', 'flatSignRetire', 'openFlatWords', 'flatWordsPossession', 'flatManagerPossession',
    'managerWords', 'managerSeed',
  ].sort())
})

it('rejects unpaired historical tree records before the vault can migrate them', async () => {
  const { db } = await freshDb()
  const tx = db.transaction('trees', 'readwrite')
  tx.objectStore('trees').put({ id: 'old', salt: '0x11' })
  for (const role of ['ordinary', 'fixture', 'chains', 'guardian'] as const) {
    await expect(assertWalletProfile(db, role)).rejects.toThrow('different signing setup')
  }
  db.close()
})
