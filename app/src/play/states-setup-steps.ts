// The setup's steps after its lock (play/setup-steps.tsx; Max, Q399): the words, their check and
// the last screen; and what a passkey's wallet has since Q388 and Q389: a message that asks for it,
// and Use a password instead. The passkey is the vault's own lock here, answered by this page
// (play/passkey.ts, lockWithPasskey).

import { hashMessage } from 'viem'
import { chooseSafe } from '../lib/current'
import { addSafe } from '../lib/safe-list'
import { lockWithPasskey } from './passkey'
import { SETUP_STEP, SETUP_STEP_ROUTE, type SetupStep } from './setup-steps'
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

const setup = (at: SetupStep, lock: Lock) => async (db: IDBDatabase, w: World) => {
  await alone(lock)(db, w)
  pricedAsMainnet()
  holds(w, WALLET, { eth: 0n, usdc: 0n, weth: 0n })
  SETUP_STEP.at = at
}

const STEPS: [SetupStep, string, string][] = [
  ['words', 'setup-words', 'Creating a wallet, after the lock: your 24 words, 12 selectable, whose words are new and say so; then three are asked, then the last screen (sample words)'],
  ['half', 'setup-words-half', 'A wallet an earlier version left half made: its 12 words, with no other count, and no way past their check'],
  ['last', 'setup-last', 'Creating a wallet, the last screen: your address with its picture, what alone restores it, and Start, one press with nothing to hold and no passkey asked for'],
  ['closed', 'setup-last-closed', 'The same on a day no wallet can be made: the reason, over Start'],
  ['restore', 'restore-words', 'A wallet back from its words, from “I have a wallet”, “Winterlock recovery words”: the words typed in; a wrong count is refused, repeating none of them'],
  ['live', 'restore-found', 'The wallet the words rule, its address before anything is written: other browsers can’t pay from it afterwards; hold to restore'],
  ['absent', 'restore-absent', 'No wallet of these words yet: the address it would have, and Create it, which leads to the last screen'],
  ['manager', 'restore-manager', 'The words’ manager key was changed since: said, with no way round'],
  ['safe', 'restore-safe', 'The wallet’s signers or settings were changed since: said, with no way round'],
  ['other', 'restore-other', 'A state of the wallet with no safe way on: said'],
  ['finish', 'restore-half', 'A restoring that stopped midway, on the next opening: finish it'],
  ['gate', 'security-show-words', 'Security’s “Show my recovery words”: the lock again, though the wallet is open, then the words and their check (the page’s password, or its passkey)'],
  ['reminder', 'home-words-reminder', 'Home until the words are checked, in a wallet made before it had them: one reminder, leading to them'],
  ['failed', 'setup-last-failed', 'The same after a Start that failed: why, and Start again'],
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

export const SETUP_STEP_STATES: State[] = [
  ...STEPS.flatMap(([at, id, what]) => (['password', 'passkey'] as const).map((lock) => ({ id: `${id}-${lock}`, label: `${what}. With a ${lock} as the lock`, route: at === 'reminder' ? '/' : SETUP_STEP_ROUTE, seed: setup(at, lock) }))),
  { id: 'wallet-details-signer', label: 'Your wallet’s Details, from the menu on Home: your address, then your Winterlock signer’s address and what it is for. What the setup leaves out is found here', route: `/safe/${CHAIN}/${WALLET}/details`, seed: alone('password') },
  { id: 'passkey-message', label: 'A site asks for a sign-in message in a wallet with a passkey (Q388): Sign asks for the passkey too', route: '/', seed: message(false) },
  { id: 'passkey-message-closed', label: 'The same with the passkey’s prompt closed: nothing is signed, and Sign can be pressed again', route: '/', seed: message(true) },
  { id: 'passkey-security', label: 'Security of a wallet with a passkey (Q389): Use a password instead, in the place of Change your password', route: '/security', seed: alone('passkey') },
  { id: 'passkey-to-password', label: 'Use a password instead, from Settings and Security: the passkey first, then the new password twice, then it is your lock, and where the passkey stays saved', route: '/settings/use-password', seed: alone('passkey') },
  { id: 'passkey-to-password-closed', label: 'The same with the passkey’s prompt closed: nothing changes, the passkey stays the lock', route: '/settings/use-password', seed: alone('passkey', true) },
]
