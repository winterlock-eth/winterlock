// The last screen before a wallet is made, as the wallet has it and three simpler options (Max,
// 22 Dec; play/setup-tries.tsx), each with a password and with a passkey as the lock; and what a
// passkey's wallet has since Q388 and Q389: a message that asks for it, and Use a password instead.
// The passkey is the vault's own lock here, answered by this page (play/passkey.ts, lockWithPasskey).

import { hashMessage } from 'viem'
import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { lockWithPasskey } from './passkey'
import { SETUP_TRY, SETUP_TRY_ROUTE, type SetupLook } from './setup-tries'
import { SITE_ASK, type State } from './states'
import { CHAIN, WALLET, type World, holds, password, pricedAsMainnet, sampleAccount, settings } from './world'

type Lock = 'password' | 'passkey'

/** The wallet alone, just made, with `lock`; `closes`: the passkey's prompt is closed each time. */
const alone = (lock: Lock, closes = false) => async (db: IDBDatabase, w: World) => {
  await (lock === 'passkey' ? lockWithPasskey(db, closes) : password(db))
  await settings(db, w)
  await sampleAccount(db)
  await addSafe(db, CHAIN, WALLET, true)
  await chooseSafe(db, CHAIN, WALLET)
}

const review = (look: SetupLook, lock: Lock) => async (db: IDBDatabase, w: World) => {
  await alone(lock)(db, w)
  pricedAsMainnet()
  holds(w, WALLET, { eth: 0n, usdc: 0n, weth: 0n })
  SETUP_TRY.look = look
}

const LOOKS: [SetupLook, string, string][] = [
  ['shipped', 'create-shipped', 'Creating a wallet, the last screen as the wallet has it today: both addresses, the keys explained, “No backup” as a line'],
  ['address', 'try-create-address', 'Creating a wallet, option 1 (recommended): your address alone, with its picture, as Receive shows it, and one line'],
  ['none', 'try-create-none', 'Creating a wallet, option 2: no address, one sentence and the button; the address is on Home, under Receive'],
  ['details', 'try-create-details', 'Creating a wallet, option 3: your address, and the technical part folded under Details'],
]
const LOCKS: [Lock, string][] = [
  ['password', 'a password as the lock: hold to create'],
  ['passkey', 'a passkey as the lock: it is asked for, nothing is held'],
]

const SITE = 'https://app.example.org'
const SIGN_IN = 'app.example.org wants you to sign in with your Ethereum account:\n' + WALLET + '\n\nSign in to the example.\n\nURI: https://app.example.org\nVersion: 1\nChain ID: 11155111\nNonce: 8f2k1x\nIssued At: 2026-12-22T09:00:00Z'
const message = (closes: boolean) => async (db: IDBDatabase, w: World) => {
  await alone('passkey', closes)(db, w)
  SITE_ASK.ask = {
    id: 1,
    origin: SITE,
    chain: CHAIN,
    approve: async () => {},
    reject: () => {},
    message: { method: 'personal_sign', hash: hashMessage(SIGN_IN), body: SIGN_IN, permit: false },
  }
}

export const SETUP_TRY_STATES: State[] = [
  ...LOOKS.flatMap(([look, id, what]) => LOCKS.map(([lock, how]) => ({ id: `${id}-${lock}`, label: `${what}. With ${how}`, route: SETUP_TRY_ROUTE, seed: review(look, lock) }))),
  { id: 'wallet-details-signer', label: 'Your wallet’s Details, from the menu on Home: your address, then your Winterlock signer’s address and what it is for. What the options for creating a wallet leave out is found here', route: `/safe/${CHAIN}/${WALLET}/details`, seed: alone('password') },
  { id: 'passkey-message', label: 'A site asks for a sign-in message in a wallet with a passkey (Q388): Sign asks for the passkey too', route: '/', seed: message(false) },
  { id: 'passkey-message-closed', label: 'The same with the passkey’s prompt closed: nothing is signed, and Sign can be pressed again', route: '/', seed: message(true) },
  { id: 'passkey-security', label: 'Security of a wallet with a passkey (Q389): Use a password instead, in the place of Change your password', route: '/security', seed: alone('passkey') },
  { id: 'passkey-to-password', label: 'Use a password instead, from Settings and Security: the passkey first, then the new password twice, then it is your lock, and where the passkey stays saved', route: '/settings/use-password', seed: alone('passkey') },
  { id: 'passkey-to-password-closed', label: 'The same with the passkey’s prompt closed: nothing changes, the passkey stays the lock', route: '/settings/use-password', seed: alone('passkey', true) },
]
