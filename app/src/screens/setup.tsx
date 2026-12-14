// Setting up this browser under an AdminOwner (the design "Owner state machine"): the admin key
// lives on an admin device (an offline phone or the board), or in this browser to try Winterlock
// without one; this browser makes its own device key, and the admin key puts it into one of the
// owner's slots. The screens:
//
//   /setup/start/{create|wallet|safe}
//                 the welcome's three choices: the admin key in this browser, from 12 new words,
//                 and what follows the pairing (the wallet; the wallet's address to move funds in;
//                 joining a Safe). /setup/start/{wallet|safe} first shows the intro
//                 (screens/intro.tsx), whose Next goes on to /setup/start/{wallet|safe}/next
//   /setup/device/{phone|board|browser|companion}
//                 one of the welcome's More options, which open in place: where the admin key is;
//                 `companion` (testnet builds only): both keys on the offline phone, this browser
//                 holding none
//   /setup        the same choices on a screen of their own. /setup/again/<slot>/<owner>: so, after a
//                 forgotten password's delete when a phone or a board held the admin key; on to
//                 /setup/key/again/…
//   /setup/key    the admin key read: the admin device's setup code, or in this browser 12 words
//                 made and checked (each of three positions picked from four of the words), or
//                 entered; and the owner, whose first and last 8 characters the member notes.
//                 /setup/words: the same, in this browser, at the 12 words entered.
//                 /setup/words/again[/<slot>/<owner>]: so, after a forgotten password's delete
//                 (screens/lock.tsx), with the deleted record's slot and owner: the owner the words
//                 give is compared with it, and the slot goes on to the pairing. Without them in the
//                 route, the extension's note of the delete gives them (lib/again.ts)
//   /setup/pair   this browser's device key, the request that a slot holds it, and the admin
//                 device's answer read and checked (in this browser: signed here after its own
//                 screen, and read as the board's answer is); then this browser is set up. On the
//                 trial path (12 words made in this browser) the pairing is signed at once, the
//                 first time, by the same code as its button, and one line says so.
//                 /setup/pair/again/<slot>: the same owner as before the delete; once paired, the
//                 old key's slot is next (screens/lock.tsx, AgainDone)
//
// Until the answer is in, the setup's state is kept in settings ('adminSetup'); the operation itself
// goes into the owner's list (db.ts, ops) before its request is shown, and keeps its number.

import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, bytesToHex, formatUnits, getAddress, hexToBytes } from 'viem'
import { useApp } from '../app'
import { BOARD_STORAGE_WARNING, SLOT_EXPECT_LEVEL } from '../board/client'
import { type MemberSession, memberSession } from '../core/client'
import { choosePort, serialSupported } from '../board/serial'
import { link, useLink } from '../board/link'
import { type AnswerCall, addressParts, adminWasm, answers, readAdminKey, readAnswer, requestText } from '../lib/admin'
import { type Outcome, type PairingPlan, type SlotView, SlotsFull, adminKeyNow, outcomeOn, ownerSlots, planPairing, readOwner, sameKey, shortKey, slotMarks, unchangedText, walkTo, withRelayerOps } from '../lib/admin-chain'
import { Stopped, UsedUp, applyEverywhere, firstAdminOf, handInUnsent, keepEarlier, ownerNow, whoseNumber } from '../lib/admin-apply'
import { ctxFor, short } from '../lib/chain'
import { type Derivation, derivation, EVM } from '../lib/derivation'
import { type Identity, type WalletCheck, browserCandidates, inspectWallets, recoverBrowser, recoveryAssets, singleHit } from '../lib/recover-browser'
import { persist } from '../lib/platform'
import { type ChainConfig, enabledChains } from '../lib/chains'
import { type PhoneKey, phoneRequest, phoneTreeRecord } from '../lib/companion'
import { ADMIN_KEYS, type AdminDevice, type AdminDeviceRecord, type Hex, type KeyRef, type OpRecord, type TreeRecord, ops, putOp, putSetting, setting, writeStrict } from '../lib/db'
import { assertUnlocked } from '../lib/sealed'
import { isMade, soloSafe } from '../lib/solo'
import type { CompanionPair } from '../wasm/admin'
import { RelayerError, relayerOps, relayerUrl } from '../lib/relayer'
import { addOwnSafe } from '../lib/admin-join'
import { type WordQuestion, wordCheck } from '../lib/word-check'
import { againNote, clearAgain, requireRecoveryOwner } from '../lib/again'
import { shortAddress } from '../lib/wallet-view'
import { ErrorLine, Panel, Progress, Qr, Screen, type StepSpec, Term, go, useAction, useSteps } from '../ui'
import { CodeReader } from './reader'
import { SignOperation, StopsSigning } from './admin-sign'
import { MovedHere } from './relearn'
import { SlotTwice } from './slots'

const PENDING = 'adminSetup'

/** What the welcome's choice leads to once this browser is paired: the member's Winterlock Wallet;
 * the same, then its address to move funds in from another wallet; or joining a Safe they have. */
export type Intent = 'create' | 'wallet' | 'safe'

const isIntent = (x: unknown): x is Intent => x === 'create' || x === 'wallet' || x === 'safe'

/** The sentences of the setup again after a forgotten password's delete (`again`), and of new words
 * made where an earlier set wasn't kept, in one place. */
export const TEXTS = {
  wordsAgainSubmit: 'Set this browser up again',
  ownerSame: 'This is the Winterlock signer this browser had before you reset it.',
  ownerDiffers: (before: string) => `This isn’t the Winterlock signer this browser had before you reset it (${shortAddress(before)}).`,
  /** after ownerDiffers, for 12 words entered here */
  ownerDiffersWords: 'Check that these are the right 12 words.',
  /** over 12 new words made after a set shown earlier on this setup, which nothing kept (#118) */
  wordsNew: 'These are new words. The 12 words shown before weren’t kept and are no longer valid. If you wrote them down, cross them out.',
}

/** The deleted record's slot and owner, from the route (screens/lock.tsx, KeysDeleted), when it had them. */
export interface Again {
  slot?: number
  owner?: string
}

const againPath = (a?: Again) => (a?.slot && a.owner ? `/${a.slot}/${a.owner}` : '')

interface PendingSetup {
  adminDevice: AdminDevice
  intent?: Intent
  firstAdmin?: KeyRef
  owner?: Hex
  /** Public identity required when resuming pairing after a password reset. */
  recoveryOwner?: string
  /** with the admin key in this browser: its 12 words' seed */
  adminSeed?: Hex
  adminDerivation?: Derivation
  /** the 12 words were moved here, not made here: this browser's list starts empty for them */
  wordsMovedIn?: boolean
  companion?: boolean
  recoverPhone?: boolean
  device?: { seed?: Hex; derivation?: Derivation; publicKey: Hex; keptLeaves?: Hex }
  /** the pairing operation, once planned: its number and slot, and the admin key that must sign it */
  number?: number
  slot?: number
  signer?: KeyRef
  /** the slot whose key this browser's replaces, picked when every slot held a key (#39) */
  replaces?: { slot: number; setting: number; previous?: Hex }
  /** 12 new words were shown in this browser on this setup: nothing of them, only that they were.
   * Their words live in a member session alone until their seed is in `adminSeed`, so a reload or
   * a closed panel loses them, and words made after them say the earlier set is no longer valid (#118). */
  wordsShown?: boolean
}

async function pending(db: IDBDatabase): Promise<PendingSetup | undefined> {
  const setup = await setting<PendingSetup | null>(db, PENDING)
  derivation(setup?.adminDerivation)
  derivation(setup?.device?.derivation)
  return setup ?? undefined
}

/** The pending setup, written again from an earlier screen. This browser's key stays, once made:
 * pairing again is then the same operation under the same number, which the admin device may
 * already have signed (#27). So does the note that 12 new words were shown (#118), until the
 * setup ends. */
export async function restartPending(db: IDBDatabase, fresh: PendingSetup): Promise<void> {
  const prior = await pending(db)
  // Never reuse browser keys in an offline slot, or silently turn a companion into a hot wallet.
  const device = !prior?.companion && !fresh.companion ? prior?.device : undefined
  // Switching devices or restarting a pending setup still recovers the same signer.
  const recoveryOwner = prior?.recoveryOwner ?? fresh.recoveryOwner
  await putSetting(db, PENDING, { ...fresh, recoveryOwner, ...(device ? { device } : {}), ...(prior?.wordsShown ? { wordsShown: true } : {}) } satisfies PendingSetup)
}

/** Notes in the pending setup that 12 new words are shown, and nothing of the words; true when a set
 * was shown before on this setup, which the new set replaces (#118). */
export async function noteWordsShown(db: IDBDatabase): Promise<boolean> {
  const p = await pending(db)
  if (!p?.wordsShown) await putSetting(db, PENDING, { ...(p ?? { adminDevice: 'browser' }), wordsShown: true } satisfies PendingSetup)
  return !!p?.wordsShown
}

/** Where a setup stands: the password, the admin key (12 words made here, or read), their check
 * (only for words made here), the pairing, and what follows it. */
type SetupAt = 'password' | 'key' | 'check' | 'pair' | 'last'

/** The pairing's name when both keys are on the offline phone. */
const PAIR_PHONE = 'Pair your phone'

/** The device whose key the pairing puts in a slot, in the pairing's lines: the offline phone on
 * the companion's path, which holds the keys there, else this browser (#109). */
const pairedDevice = (companion?: boolean) =>
  companion ? { it: 'Your phone', its: 'your phone’s', Its: 'Your phone’s', again: 'Pair your phone again' } : { it: 'This browser', its: 'this browser’s', Its: 'This browser’s', again: 'Pair this browser again' }

const LAST: Record<Intent | 'none', string> = {
  create: 'Your Winterlock Wallet',
  wallet: 'Move your funds in',
  safe: 'Join your Safe',
  none: 'Your wallet or a team’s Safe',
}

/** The setup's step bar, its step at hand `at`; `companion`: both keys on the offline phone, so the
 * phone is paired, not this browser. */
export function setupSteps(at: SetupAt, o: { intent?: Intent; newWords: boolean; companion?: boolean }): StepSpec {
  const steps: [SetupAt, string][] = [
    ['password', 'Choose a password'],
    ['key', o.newWords ? 'Your 12 words' : 'Your admin key'],
    ...(o.newWords ? [['check', 'Check your words'] as [SetupAt, string]] : []),
    ['pair', o.companion ? PAIR_PHONE : 'Pair this browser'],
    ['last', LAST[o.intent ?? 'none']],
  ]
  return { label: 'Setting up this browser', at: steps.findIndex(([k]) => k === at), steps: steps.map(([, name]) => name) }
}

/** The step bar for the password, before a setup: from the path the welcome chose. */
export function passwordSteps(path: string): StepSpec {
  const [, , kind, intent] = path.split('/')
  return setupSteps('password', isIntent(intent) ? { intent, newWords: true } : { newWords: false, companion: kind === 'device' && intent === COMPANION })
}

const isDevice = (x: unknown): x is AdminDevice => x === 'phone' || x === 'board' || x === 'browser'

/** Where the 12 words in this browser stand: the choice of new or moved words, the new ones shown,
 * their check, or the words entered. */
type WordsStage = 'choose' | 'show' | 'check' | 'enter'

/** The admin key's screen's heading at each stage of the words in this browser; `again`: the words
 * entered after a forgotten password's delete. */
const WORDS_TITLES: Record<WordsStage | 'again', string> = {
  choose: 'Your admin key',
  show: 'Write down your 12 words',
  check: 'Check your words',
  enter: 'Move your 12 words here',
  again: 'Enter your 12 words',
}

/** The More options choice that keeps both keys on the offline phone (testnet builds only). */
export const COMPANION = 'companion'

/** The welcome's choice (#/setup/start/{intent}): the admin key in this browser, from 12 new words,
 * then what the choice leads to; or one of its More options (#/setup/device/{device}): where the
 * admin key is. Written once the password is set, as the setup under way is sealed with it. */
export function StartSetup(props: { intent?: string; device?: string }) {
  const { env } = useApp()
  useEffect(() => {
    const intent = isIntent(props.intent) ? props.intent : undefined
    const fresh: PendingSetup =
      __COMPANION_PHONE__ && props.device === COMPANION
        ? { adminDevice: 'phone', companion: true }
        : isDevice(props.device)
          ? { adminDevice: props.device }
          : { adminDevice: 'browser', ...(intent ? { intent } : {}) }
    restartPending(env.db, fresh).then(() => location.replace('#/setup/key'))
  }, [])
  return (
    <Screen title="Your admin key" back="/" testid="setup-start">
      <p class="t-muted">Opening…</p>
    </Screen>
  )
}

/** An address with its first and last 8 characters set apart, as the admin device shows it. */
export function OwnerAddress(props: { address: string; testid?: string }) {
  const p = addressParts(props.address)
  return (
    <p class="owner-address" data-testid={props.testid ?? 'owner-address'} data-value={getAddress(props.address)}>
      <code>
        <span class="dim">0x</span>
        <strong>{p.head}</strong> <span class="dim">{p.middle}</span> <strong>{p.tail}</strong>
      </code>
    </p>
  )
}

// --- 1: where the admin key is ---

/** Where the admin key lives: the question and its two tips, the three places, and what keeping it
 * in this browser risks, the one line under the choices. The welcome's More options opens them in
 * place; the screen of their own (/setup) shows them after a forgotten password's delete and on the
 * way back from the admin key's screen. Laid out by the column they stand in. `companionNote`: a
 * line right under the choice of both keys on the offline phone, which it explains. */
export function AdminDeviceChoices(props: { onChoose(d: AdminDevice, companion?: boolean): void; disabled?: boolean; companionNote?: ComponentChildren }) {
  return (
    <>
      <p>
        Where does your{' '}
        <Term tip="Your 12 words and key version determine your admin key. It adds and removes device keys. It never signs transactions for your wallet or your Safes.">
          admin key
        </Term>{' '}
        live?{' '}
        <Term tip="Keep your admin key offline to protect your words. By default this browser makes a separate key for transactions. With both keys on an offline phone, the phone also signs transactions.">
          Offline is safest.
        </Term>
      </p>
      <p class="t-small" data-testid="admin-move-later">
        <Term tip="You can start in this browser and move your admin key to a phone or the board later: the device makes new words for it.">Start here, move it later</Term>
        {' · '}
        <Term tip="The phone and this browser talk through QR codes: one code to the phone, an animated code back. The board talks over its USB cable and needs firmware 0.4.0 or newer. It keeps nothing but your 12 words, and shows each operation before it signs.">
          How the phone and the board connect
        </Term>
      </p>
      <div class="actions" data-testid="admin-choices">
        <button type="button" class="btn btn--secondary" data-testid="admin-phone" disabled={props.disabled} onClick={() => props.onChoose('phone')}>
          An old phone with Winterlock Signer
        </button>
        <button type="button" class="btn btn--secondary" data-testid="admin-board" disabled={props.disabled} onClick={() => props.onChoose('board')}>
          The Winterlock board, over USB
        </button>
        {__COMPANION_PHONE__ && (
          <>
            <button type="button" class="btn btn--secondary" data-testid="companion-phone" disabled={props.disabled} onClick={() => props.onChoose('phone', true)}>
              Both keys on an offline phone (testnet)
            </button>
            {props.companionNote}
          </>
        )}
        <button type="button" class="btn btn--secondary" data-testid="admin-browser" disabled={props.disabled} onClick={() => props.onChoose('browser')}>
          In this browser, to try Winterlock
        </button>
      </div>
      <p class="t-small" data-testid="admin-browser-note">
        In this browser, your admin key sits beside this browser’s key: whatever takes over this browser can spend from your wallet and Safes, and{' '}
        <Term tip="That locks your words out. Your password encrypts both keys in this browser’s files; it doesn’t stop malware on this computer or anything that takes over this browser. Keep your 12 words, key version and signer address for recovery.">
          replace your admin key
        </Term>
        .
      </p>
    </>
  )
}

/** `again`: after a forgotten password's delete, the deleted record's slot and owner, carried on. */
export function ChooseAdminDevice(props: { again?: Again } = {}) {
  const { env } = useApp()
  async function choose(adminDevice: AdminDevice, companion = false) {
    await restartPending(env.db, { adminDevice, companion, recoveryOwner: props.again?.owner })
    go(props.again ? `/setup/key/again${againPath(props.again)}` : '/setup/key')
  }
  return (
    <Screen title="Your admin key" back="/" testid="setup-choose" steps={setupSteps('key', { newWords: false })}>
      <AdminDeviceChoices onChoose={choose} />
    </Screen>
  )
}

// --- 2: the admin key and the owner ---

export function ReadAdminKey(props: { words?: boolean; again?: Again } = {}) {
  const { env } = useApp()
  /** the setup again after the delete, by its route */
  const again = props.again
  /** the deleted record's owner and slot: the route's, or the extension's note of the delete
   * (lib/again.ts), for a side panel closed in between */
  const [known, setKnown] = useState<Again | null>()
  /** `deviceKey`: the board's or the phone's own key, which signs; `recovered`: a board recovered
   * from its words that adopted no owner */
  const [read, setRead] = useState<{ firstAdmin: KeyRef; owner: Hex; adminSeed?: Hex; adminDerivation?: Derivation; wordsMovedIn?: boolean; moved?: number; deviceKey?: KeyRef; recovered?: boolean; phoneKey?: Hex; recoverPhone?: boolean } | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [busy, setBusy] = useState(false)
  /** the member says the admin key moved to these words (screens/relearn.tsx, MovedHere) */
  const [movedHere, setMovedHere] = useState(false)
  /** the member says these words make their owner, after the offer a recovered board shows first */
  const [ownOwner, setOwnOwner] = useState(false)

  /** The board's key, or the owner it became the admin key of (#14): that owner's first admin key,
   * which its address follows from, comes from the relayer, checked here. A board recovered from its
   * words that adopted none: the member is asked first whether its admin key moved to them. */
  async function fromBoard(r: BoardRead) {
    setError(null)
    setMovedHere(false)
    setOwnOwner(false)
    if (!r.adopted) return setRead({ firstAdmin: r.firstAdmin, owner: r.owner, deviceKey: r.firstAdmin, recovered: r.recovered })
    try {
      setRead({ firstAdmin: await firstAdminOf(env.db, r.adopted.owner), owner: getAddress(r.adopted.owner), moved: r.adopted.number })
    } catch (e) {
      setError(short(e))
    }
  }

  const [companion, setCompanion] = useState(false)
  async function readSetup(text: string) {
    if (!companion) return { ...await readAdminKey(text), phoneKey: undefined }
    const raw = (await adminWasm()).companionSetup(text)
    const admin = await readAdminKey(raw.slice(32))
    const phoneKey = bytesToHex(raw.slice(0, 32))
    if (phoneKey === admin.key || /^0x0+$/.test(phoneKey)) throw new Error('Use an independent phone transaction key.')
    return { ...admin, phoneKey }
  }

  function onText(text: string): boolean {
    if (companion ? !/^ur:winterlock-companion-(?:key|recover)\//i.test(text.trim()) : !/^ur:winterlock-admin-key\//i.test(text.trim())) throw new Error('That isn’t Winterlock Signer’s setup code.')
    if (busy) return true
    setBusy(true)
    readSetup(text)
      .then((r) => {
        if (!r.ownerMatches) throw new Error('The signer in this setup code doesn’t follow from its admin key: don’t use it.')
        const key = { verifier: r.verifier, key: r.key }
        setMovedHere(false)
        setRead({ firstAdmin: key, owner: getAddress(r.owner), deviceKey: key, phoneKey: r.phoneKey, recoverPhone: /^ur:winterlock-companion-recover\//i.test(text.trim()) })
      })
      .catch((e) => setError(short(e)))
      .finally(() => setBusy(false))
    return true
  }

  const [device, setDevice] = useState<AdminDevice | null>(props.words ? 'browser' : null)
  /** in this browser: where the 12 words stand, which the screen's heading names */
  const [stage, setStage] = useState<WordsStage>(props.words ? 'enter' : 'choose')
  const [intent, setIntent] = useState<Intent | undefined>(undefined)
  useEffect(() => {
    Promise.all([pending(env.db), againNote(env.db, true)]).then(([p, note]) => {
      setCompanion(!props.words && !!p?.companion)
      setIntent(props.words ? undefined : p?.intent)
      if (!props.words) setDevice(p?.adminDevice ?? 'phone')
      setKnown(note ?? (p?.recoveryOwner ? { ...again, owner: p.recoveryOwner } : again?.owner ? again : null))
    }).catch(e => setError(short(e)))
  }, [])

  // Wait for the session note even when the extension panel reopened without a route.
  if (known === undefined) return <Screen title="Checking your previous signer" back="/"><ErrorLine error={error} /></Screen>

  async function leaveRecovery() {
    await putSetting(env.db, PENDING, null)
    await clearAgain(env.db)
    go('/')
  }
  const different = known?.owner && (
    <details class="disclosure" data-testid="different-wallet">
      <summary>Set up a different wallet</summary>
      <p>This ends recovery. A new wallet has a different address and cannot spend the original wallet’s funds.</p>
      <button type="button" class="btn btn--secondary" data-testid="leave-recovery" onClick={leaveRecovery}>End recovery and return to setup</button>
    </details>
  )
  if (known?.owner && intent)
    return <Screen title="Previous wallet found" back="/"><p>Recover your previous signer with the original words and key version, or end recovery to set up a different wallet.</p>
      <button type="button" class="btn btn--primary" onClick={() => go('/setup/again' + againPath(known))}>Recover previous signer</button>{different}</Screen>

  // set up again after the delete: the owner the admin key gives, against the deleted record's
  const same = known?.owner && read ? known.owner.toLowerCase() === read.owner.toLowerCase() : null
  // Only fold the comparison on a first setup. Always confirm a restored signer.
  const foldComparison = same === null && device === 'browser' && !read?.wordsMovedIn

  async function next() {
    if (!read || same === false) return
    try {
      await requireRecoveryOwner(env.db, read.owner, known?.owner)
    } catch (e) {
      setError(short(e))
      return
    }
    await restartPending(env.db, {
      recoveryOwner: known?.owner,
      adminDevice: device ?? 'phone',
      ...(read!.phoneKey ? { companion: true, recoverPhone: read!.recoverPhone, device: { publicKey: read!.phoneKey } } : {}),
      ...(intent ? { intent } : {}),
      firstAdmin: read!.firstAdmin,
      owner: read!.owner,
      adminSeed: read!.adminSeed,
      adminDerivation: read!.adminDerivation,
      ...(read!.wordsMovedIn ? { wordsMovedIn: true } : {}),
    })
    // the same owner: its old key's slot is next, once paired
    go(same && known?.slot ? `/setup/pair/again/${known.slot}` : '/setup/pair')
  }

  // a board or a phone that adopted no owner: its words may have become another owner's admin key
  const mayHaveMoved = !companion && !!read && read.moved === undefined && !!read.deviceKey && (device === 'board' || device === 'phone')
  const deviceName = device === 'board' ? 'board' : 'phone'
  const moved =
    mayHaveMoved &&
    (movedHere ? (
      <MovedHere
        device={device as 'board' | 'phone'}
        deviceKey={read!.deviceKey!}
        ownOwner={getAddress(read!.owner)}
        expectedOwner={known?.owner}
        onBack={() => setMovedHere(false)}
        onDone={(r) => {
          setMovedHere(false)
          setRead({ firstAdmin: r.firstAdmin, owner: r.owner, moved: r.moved })
        }}
      />
    ) : (
      device === 'board' &&
      same !== false && read!.recovered &&
      !ownOwner && (
        <Panel title="Did your admin key move to these words?" tone="warn" testid="moved-offer">
          <p data-testid="moved-offer-says">
            Did your Winterlock signer’s admin key move to this board’s key? If so, the board must relearn the original signer. Otherwise, check the signer for these words and the key version selected on the board.
          </p>
          <OwnerAddress address={read!.owner} testid="moved-own-owner" />
          <div class="actions">
            <button class="btn btn--primary" type="button" data-testid="moved-yes" onClick={() => setMovedHere(true)}>
              My admin key moved to these words
            </button>
            <button type="button" class="btn btn--secondary" data-testid="moved-no" onClick={() => setOwnOwner(true)}>
              No, use this signer
            </button>
          </div>
        </Panel>
      )
    ))

  // the step bar: the pairing comes next once the signer is read; before, the admin device's own
  // step (in this browser, BrowserKey's stage decides)
  const steps = read
    ? setupSteps('pair', { intent, newWords: device === 'browser' && !read.wordsMovedIn, companion })
    : device && device !== 'browser'
      ? setupSteps('key', { intent, newWords: false, companion })
      : null
  // the heading names the step: once read, the signer the admin key gives
  const title = read ? 'Your Winterlock signer' : device !== 'browser' ? 'Read your admin key' : WORDS_TITLES[stage === 'enter' && again ? 'again' : stage]
  return (
    <Screen
      title={title}
      back={again ? (props.words ? `/keys-deleted/browser${againPath(again)}` : `/setup/again${againPath(again)}`) : intent ? '/' : '/setup'}
      testid="setup-key"
      steps={steps}
    >
      {moved}
      {!read && device === 'board' && (
        <>
          <BoardKey onRead={fromBoard} recovering={!!known?.owner} />
          <ErrorLine error={error} />
        </>
      )}
      {!read && device === 'browser' && <BrowserKey knownOwner={known?.owner} intent={intent} onRead={setRead} onStage={setStage} noteShown={() => noteWordsShown(env.db)} enter={props.words} again={!!again} />}
      {!read && device === 'phone' ? (
        <>
          {companion ? (
            <p>Scan the setup code in Winterlock Signer on the offline phone. To replace a lost phone, enter the original 12 words on the new offline phone and choose Testnet companion → Recover a lost phone. Keep the words off this computer.</p>
          ) : (
            <p>Open Winterlock Signer on your phone. {known?.owner ? 'Enter your original words and choose the matching key version.' : 'Make new words and record the key version, or enter your words and check the version.'} Then read the setup code it shows.</p>
          )}
          <CodeReader what="its setup code" onText={onText} testid="key-reader" />
          <ErrorLine error={error} />
        </>
      ) : !read || moved ? null : (
        <>
          <Panel tone={same === false ? 'warn' : 'ok'} testid="owner-read">
            <OwnerAddress address={read.owner} />
            {read.adminDerivation && (
              <p class="t-small" data-testid="backup-derivation">
                {read.wordsMovedIn ? 'Check this signer against your records.' : 'Keep the full signer address and key version with your 12 words.'}
                {' '}Key derivation · {read.adminDerivation === EVM ? 'ERC-8499 EVM (slip44:60)' : 'ERC-8499 legacy (direct)'}
              </p>
            )}
            {read.moved !== undefined && (
              <p data-testid="owner-moved">
                The {device === 'phone' ? 'signer app' : 'board'} became this signer’s admin key with operation {read.moved}: it signs for this signer only.
              </p>
            )}
            {same !== null && (
              <p class={same ? undefined : 'error'} data-testid="owner-again" data-same={same ? 'yes' : 'no'}>
                {same ? TEXTS.ownerSame : `${TEXTS.ownerDiffers(getAddress(known!.owner!))}${read.wordsMovedIn ? ` ${TEXTS.ownerDiffersWords}` : ''}`}
              </p>
            )}
            {same === false && <p>Pairing is blocked. Check the original words and key version on your device. If the admin key moved, verify the move for your previous signer.</p>}
            {same !== null ? null : foldComparison ? (
              // the trial path: no other owners yet, so the comparison waits behind a click
              <details class="disclosure" data-testid="owner-compare">
                <summary class="disclosure__summary">For joining a team’s Safe later</summary>
                <div class="disclosure__body">
                  <p>When the signers of a team’s Safe add your Winterlock signer, compare the first 8 and the last 8 characters, in bold above, with the address their wallet shows.</p>
                </div>
              </details>
            ) : (
              <p>
                <strong data-testid="owner-write-down">Write down the full signer address and key version.</strong>{device === 'browser' || (device === 'phone' && read.moved !== undefined) ? '' : ` The ${device === 'board' ? 'board' : 'phone'} shows the same.`} When your Safe’s other signers add your Winterlock signer, compare the full address with the one their wallet shows.
              </p>
            )}
            {same === null && (
              <p class="t-small" data-testid="owner-what">
                <Term
                  tip={`Your Winterlock signer is the address that signs with your keys: the only signer of your Winterlock Wallet, and the signer a team adds to its Safe. ${
                    read.moved !== undefined
                      ? `The address stays the same on every chain. It comes from your first admin key and stays unchanged when the admin key moves to the ${deviceName}.`
                      : 'Your 12 words and key version determine your first admin key and signer address. The address is the same on every chain.'
                  }`}
                >
                  What this address is
                </Term>
              </p>
            )}
            {read.recoverPhone && (
              <p data-testid="recover-phone">
                Check this signer against your records. The next step replaces the lost transaction key. This phone will use a fresh key and a new signing tree.
              </p>
            )}
          </Panel>
          <div class="actions">
            <button class="btn btn--primary" type="button" data-testid="key-next" disabled={same === false} onClick={next}>
              {/* the trial path folds the 16 characters away: nothing to have written down */}
              {same === false ? 'Pairing blocked' : read.wordsMovedIn ? 'Confirm signer' : same || foldComparison ? 'Continue' : 'I wrote them down'}
            </button>
            {mayHaveMoved && (
              <button type="button" class="btn btn--secondary" data-testid="moved-yes" onClick={() => setMovedHere(true)}>
                My admin key moved to these words
              </button>
            )}
            {device === 'phone' && (
              <button type="button" class="btn btn--secondary" data-testid="key-read-again" onClick={() => setRead(null)}>
                Read another code
              </button>
            )}
          </div>
          <ErrorLine error={error} />
        </>
      )}
      {different}
    </Screen>
  )
}

/** The admin key in this browser: 12 new words, shown once and three of them checked (each picked
 * from four of the member's own words, so the check covers their order), or the 12 words of a
 * signer this member has, moved here; then the admin key, read as the board's setup payload is.
 * With a choice from the welcome (`intent`), the words are made at once; `enter`: at the 12 words
 * entered (/setup/words), and `again`, after a forgotten password's delete. The words live in a
 * member session (a worker of their own), which ends when this screen does; the check's choices are
 * made from the copy shown. The words belong in one place (one browser profile, one phone or one
 * board): the same words in two places can sign two operations under one number, so moving them
 * here asks the member to say they are nowhere else; the extension can't check that. `noteShown`:
 * notes in the setup under way that new words are shown, true when a set was shown before (#118). */
export function BrowserKey(props: { knownOwner?: string; intent?: Intent; onRead(r: { firstAdmin: KeyRef; owner: Hex; adminSeed: Hex; adminDerivation: Derivation; wordsMovedIn?: boolean }): void; onStage?(stage: WordsStage): void; noteShown(): Promise<boolean>; enter?: boolean; again?: boolean }) {
  const [stage, setStageOnly] = useState<WordsStage>(props.enter ? 'enter' : 'choose')
  const [words, setWords] = useState<string[]>([])
  /** these words replace a set shown before on this setup, which a reload or a closed panel lost */
  const [replaced, setReplaced] = useState(false)
  const [questions, setQuestions] = useState<WordQuestion[]>([])
  /** the check, a word at a time: the question at hand, and a pick being checked */
  const [at, setAt] = useState(0)
  const [checking, setChecking] = useState(false)
  const firstChoice = useRef<HTMLButtonElement>(null)
  const [text, setText] = useState('')
  const { env } = useApp()
  const [address, setAddress] = useState('')
  const [checks, setChecks] = useState<WalletCheck[] | null>(null)
  const [nowhereElse, setNowhereElse] = useState(false)
  const [wrong, setWrong] = useState<string | null>(null)
  const session = useRef<MemberSession | null>(null)
  const act = useAction()
  /** A new stage leaves the error of the one before behind: a failed make isn't the form's (#119). */
  function setStage(s: WordsStage) {
    act.setError(null)
    setStageOnly(s)
  }
  /** the 12 words being made, from the first render on with a choice from the welcome: the choice
   * of making or moving them stays hidden meanwhile, so a tap on it can't be overtaken by the words */
  const [making, setMaking] = useState(!!props.intent)
  useEffect(() => () => session.current?.end(), [])
  // the welcome's choices make new words: at once
  useEffect(() => {
    if (props.intent) void makeWords()
  }, [])
  useSteps(setupSteps(stage === 'check' ? 'check' : 'key', { intent: props.intent, newWords: stage === 'show' || stage === 'check' || !!props.intent }), [stage])
  useEffect(() => props.onStage?.(stage), [stage])
  // the next word's choices take the focus from the pick that went
  useEffect(() => {
    if (stage === 'check' && at > 0) firstChoice.current?.focus()
  }, [at])

  function fresh() {
    session.current?.end()
    session.current = memberSession()
    return session.current
  }
  async function makeWords() {
    setMaking(true)
    try {
      await persist()
      const made = await act.run(async () => {
        const ws = await fresh().call<string[]>('newAdminPhrase', { derivation: EVM })
        // noted before they show, so that a set made after a reload says these are no longer valid
        return { ws, replaced: await props.noteShown() }
      })
      if (made) {
        setWords(made.ws)
        setReplaced(made.replaced)
        setStage('show')
      }
    } finally {
      setMaking(false)
    }
  }
  function hide() {
    setQuestions(wordCheck(words))
    setAt(0)
    setWrong(null)
    setStage('check')
  }
  function endSession() {
    session.current?.end()
    session.current = null
    setWords([])
    setChecks(null)
  }

  async function done(restored?: Identity) {
    const r = await act.run(async (step) => {
      const s = session.current!
      step('Checking your admin key')
      const k: Identity = restored ?? { ...await readAdminKey(await s.call<Uint8Array>('adminInfo')), derivation: EVM }
      if (!k.ownerMatches) throw new Error('The signer doesn’t follow from this admin key. Stop here.')
      const entropy = await s.call<Uint8Array>('adminSeed')
      const seed = bytesToHex(entropy)
      entropy.fill(0)
      return { firstAdmin: { verifier: k.verifier, key: k.key }, owner: getAddress(k.owner) as Hex, adminSeed: seed, adminDerivation: k.derivation, ...(restored ? { wordsMovedIn: true } : {}) }
    })
    endSession()
    if (r) props.onRead(r)
  }
  /** A pick for the word at hand: a wrong one stops the check, until the words are shown again;
   * a right one goes on to the next word, and after the last the admin key is made. */
  async function pick(answer: string) {
    const q = questions[at]
    setChecking(true)
    let right: boolean
    try {
      right = await session.current!.call<boolean>('checkWord', { position: q.position, answer })
    } finally {
      setChecking(false)
    }
    if (!right) return setWrong(`That isn’t word #${q.position}. Look at your words again.`)
    if (at + 1 < questions.length) setAt(at + 1)
    else await done()
  }
  async function enter(e: Event) {
    e.preventDefault()
    setWrong(null)
    // the words belong in one place: not without the member saying they are nowhere else
    if (!nowhereElse) return setWrong('Tick the box first: these words must be in no other browser, and on no phone or board.')
    await persist()
    try {
      await fresh().call('fromAdminPhrase', { text })
    } catch (err) {
      setWrong(`Those aren’t 12 words of an admin key: ${short(err)}`)
      return
    }
    setText('')
    const result = await act.run(async step => {
      step('Checking both key versions')
      const candidates = await browserCandidates(session.current!)
      if (props.knownOwner || address.trim()) return recoverBrowser(candidates, props.knownOwner, address)
      step('Checking both signers and personal wallet balances on the enabled networks')
      return inspectWallets(env, candidates)
    })
    if (!result) return endSession()
    if (Array.isArray(result)) return setChecks(result)
    await done(result)
  }

  if (act.busy || making) return <Progress step={act.step} started={act.started} />
  if (checks) {
    const hit = singleHit(checks)
    const review = (expected: string) => {
      try {
        const k = recoverBrowser(checks.map(c => c.key), props.knownOwner, expected)
        void done(k)
      } catch (e) {
        setWrong(short(e))
      }
    }
    return (
      <div data-testid="recovery-choices">
        <p>Each key version gives you a different signer and personal wallet from the same 12 words. Check the full addresses against your backup or a transfer you received.</p>
        <p class="t-small">A wallet can receive funds before its first payment. Anyone can send funds to either address. A balance alone cannot identify your wallet.</p>
        <details class="disclosure">
          <summary>Which balances did Winterlock check?</summary>
          {enabledChains().map(chain => <p key={chain.id}>{chain.name} · {recoveryAssets(chain.id).map(a => a.symbol).join(', ')}</p>)}
          <p>For other tokens, use the receiving address from a past transfer.</p>
        </details>
        {checks.map(c => (
          <Panel key={c.key.derivation} testid="recovery-candidate" title={c.key.derivation === EVM ? 'EVM (slip44:60)' : 'Legacy (direct)'}>
            <p>Personal wallet</p>
            <OwnerAddress address={soloSafe(c.key.owner)} testid="candidate-wallet" />
            {c.balances.map(b => <p class="t-small" key={b.chain + b.symbol}>{b.chain} · {formatUnits(b.amount, b.decimals)} {b.symbol}</p>)}
            {c.incomplete ? <p>Some checks failed. Use an address from your records.</p> : !c.balances.length && <p class="t-small">No balance found for the assets checked.</p>}
            <p>Winterlock signer</p>
            <OwnerAddress address={c.key.owner} testid="candidate-signer" />
            {(c.deployed || !c.incomplete) && <p class="t-small">{c.deployed ? 'Signer contract verified' : 'Signer contract not deployed'}</p>}
            {hit === c && <button class="btn btn--secondary" type="button" data-testid="review-wallet" onClick={() => review(c.key.owner)}>I recognize this wallet</button>}
          </Panel>
        ))}
        <p>{hit ? 'You can also check an address from your records.' : 'The search could not identify a single wallet. Enter the full address from your records to continue.'}</p>
        <label>
          Original signer or personal wallet address
          <input class="input" type="text" data-testid="verify-recovery-address" autocomplete="off" spellcheck={false} value={address} onInput={e => setAddress(e.currentTarget.value)} />
        </label>
        <ErrorLine error={wrong} />
        <div class="actions">
          <button type="button" class="btn btn--primary" disabled={!address.trim()} data-testid="verify-wallet" onClick={() => review(address)}>Check address</button>
          <button type="button" class="btn btn--secondary" data-testid="recovery-cancel" onClick={() => { endSession(); setAddress(''); setWrong(null); setNowhereElse(false) }}>Cancel recovery</button>
        </div>
      </div>
    )
  }
  if (stage === 'show')
    return (
      <>
        {replaced && (
          <Panel tone="warn" testid="admin-words-new">
            <p>{TEXTS.wordsNew}</p>
          </Panel>
        )}
        <div class="word-grid" data-testid="admin-words-card">
          <ol class="word-grid__list" data-testid="admin-words" data-value={words.join(' ')}>
            {words.map((w, i) => (
              <li key={i} class="word-grid__item">
                <span class="word-grid__num">{String(i + 1).padStart(2, '0')}</span>
                <span class="word-grid__word">{w}</span>
              </li>
            ))}
          </ol>
        </div>
        <details class="disclosure" data-testid="admin-words-what">
          <summary class="disclosure__summary">What these words are</summary>
          <div class="disclosure__body">
            <p class="t-small">Keep each word with its number. Write down ERC-8499 EVM (slip44:60) and the full signer address shown after the word check. You can use that address to recover without a network search.</p>
            <p class="t-small">
              Try Winterlock with your admin key in this browser, and move it to an old phone or the Winterlock board whenever you like: the device makes new words for it. {props.intent === 'safe' ? 'Your Safe' : 'Your wallet'}, its address and its funds stay as
              they are.
            </p>
          </div>
        </details>
        <div class="actions">
          <button class="btn btn--primary" type="button" data-testid="admin-words-written" onClick={hide}>
            I wrote them down
          </button>
        </div>
      </>
    )
  if (stage === 'check') {
    const q = questions[at]
    return (
      <div class="spaced" data-testid="admin-words-check">
        <fieldset key={q.position} class="word-check" data-testid={`check-word-${at}`} data-position={q.position} disabled={checking || !!wrong}>
          <legend class="word-check__ask">
            Word #{q.position}{' '}
            <span class="word-check__count">
              <span class="sr-only">, </span>
              {at + 1} of {questions.length}
            </span>
          </legend>
          <div class="word-check__choices">
            {q.choices.map((c, i) => (
              <button key={c} ref={i === 0 ? firstChoice : undefined} type="button" class="btn btn--secondary word-check__choice" data-testid="check-choice" value={c} onClick={() => pick(c)}>
                {c}
              </button>
            ))}
          </div>
        </fieldset>
        <ErrorLine error={wrong ?? act.error} />
        {wrong && (
          <div class="actions">
            <button type="button" class="btn btn--primary" data-testid="check-show-again" onClick={() => setStage('show')}>
              Show my words again
            </button>
          </div>
        )}
      </div>
    )
  }
  if (stage === 'enter')
    return (
      // after the delete (`again`), the words come back to this browser: the heading says so
      <form class="panel" onSubmit={enter} data-testid={props.again ? 'admin-words-again' : undefined}>
        {!props.again && (
          <p>
            Only if{' '}
            <Term tip="The same words in two places can sign two different operations under one number, and then your chains can differ.">no other place holds these words</Term>: the
            browser that held them lost its data, or Winterlock was removed from it.
          </p>
        )}
        <label>
          Your 12 words
          <textarea class="input" data-testid="admin-phrase-input" rows={3} autocomplete="off" autocapitalize="none" spellcheck={false} value={text} onInput={(e) => setText((e.target as HTMLTextAreaElement).value)} />
        </label>
        {props.knownOwner ? (
          <p class="t-small">We’ll check both key versions against your previous signer {shortAddress(getAddress(props.knownOwner))}.</p>
        ) : (
          <>
            <label>
              Winterlock signer or personal wallet address (optional)
              <input class="input" type="text" data-testid="recovery-address" placeholder="0x…" autocomplete="off" spellcheck={false} value={address} onInput={e => setAddress(e.currentTarget.value)} />
            </label>
            <p class="t-small">Use an address from your records, never a team Safe. Leave it blank to check both possible signers and both personal wallets for ETH and common tokens. Network providers can link all four addresses.</p>
          </>
        )}
        <label class="check">
          <input type="checkbox" data-testid="admin-words-nowhere-else" checked={nowhereElse} onChange={(e) => setNowhereElse((e.target as HTMLInputElement).checked)} />
          These words are in no other browser, and on no phone or board.
        </label>
        <ErrorLine error={wrong ?? act.error} />
        <div class="actions row">
          <button class="btn btn--primary" type="submit" data-testid="admin-phrase-submit" disabled={!text.trim() || !nowhereElse}>
            {props.again ? TEXTS.wordsAgainSubmit : 'Move them here'}
          </button>
          {!(props.again && props.enter) && (
            <button type="button" class="btn btn--secondary" onClick={() => setStage('choose')}>
              Back
            </button>
          )}
        </div>
      </form>
    )
  return (
    <>
      <p>
        Your admin key depends on your key version and{' '}
        <Term tip="Make new ones, or move the 12 words of a signer you have to this browser: then this browser pairs as one more of its devices.">12 words</Term>.
      </p>
      <ErrorLine error={act.error} />
      <div class="actions">
        {!props.knownOwner && <button class="btn btn--primary" type="button" data-testid="browser-new" onClick={makeWords}>
          Make my 12 words
        </button>}
        <button type="button" class="btn btn--secondary" data-testid="browser-have" onClick={() => setStage('enter')}>
          Move my 12 words to this browser
        </button>
      </div>
    </>
  )
}

/** What the board's admin key reading gives: its own key and the owner that key makes, and the
 * owner it became the admin key of, if any (#14: STATUS's `adopted`). */
export interface BoardRead {
  firstAdmin: KeyRef
  owner: Hex
  adopted: { owner: Address; number: number } | null
  /** STATUS: the board was recovered from its words (its log started empty then) */
  recovered: boolean
}

/** The board as the admin device: connected, set up or recovered with 12 words if blank, unlocked;
 * then its admin key, read as the phone's setup code is. `fresh`: for a move of the admin key to
 * it, set up with new words only. */
export function BoardKey(props: { onRead(r: BoardRead): void; fresh?: boolean; recovering?: boolean }) {
  const s = useLink()
  const act = useAction()
  const st = s.phase === 'connected' ? s.status : null
  const [all, setAll] = useState(false)

  async function connectTo(kind: 'serial' | 'virtual') {
    await persist()
    await act.run(async () => {
      if (kind === 'virtual') await link.connectVirtual()
      else await link.connectSerial(await choosePort(all))
    })
  }

  async function readKey() {
    const r = await act.run(async () => {
      const c = link.need()
      const k = await readAdminKey(await c.adminInfo())
      if (!k.ownerMatches) throw new Error('The signer the board names doesn’t follow from its admin key: don’t use it.')
      const st = await c.status()
      return { firstAdmin: { verifier: k.verifier, key: k.key }, owner: getAddress(k.owner) as Hex, adopted: st.adopted, recovered: st.recovered }
    })
    if (r) props.onRead(r)
  }

  async function begin(what: 'setup' | 'recover') {
    await act.run(async (step, signal) => {
      const c = link.need()
      if (what === 'setup') {
        step('Write down the board’s key version and its 12 words in order, four per page. Then it asks for three of them, and for a PIN of 4 to 8 digits, twice')
        await c.setup(crypto.getRandomValues(new Uint8Array(32)), { signal })
      } else {
        step('Enter your 12 words on the board. Choose EVM or legacy from your backup and check the full address before setting a PIN. If the board skips the choice, it only supports legacy words.')
        await c.recover({ signal })
      }
    })
    await link.refresh()
  }

  // an unlocked admin device: its key, once
  useEffect(() => {
    if (st?.state === 'unlocked' && st.admin && st.protocol >= SLOT_EXPECT_LEVEL && !act.busy && !act.error) void readKey()
  }, [st?.state, st?.admin])

  if (s.phase !== 'connected')
    return (
      <>
        <p>Connect your board by its USB cable, in an up-to-date Chrome, Edge or Brave on a computer.</p>
        <div class="actions">
          <label class="t-small row-label">
            <input type="checkbox" checked={all} onChange={(e) => setAll((e.target as HTMLInputElement).checked)} /> Show all serial ports (if your board’s USB chip isn’t listed)
          </label>
          <button class="btn btn--primary" type="button" data-testid="connect-usb" disabled={!serialSupported() || act.busy} onClick={() => connectTo('serial')}>
            Connect the board
          </button>
          {__VIRTUAL_BOARD__ && (
            <button type="button" class="btn btn--secondary" data-testid="connect-virtual" disabled={act.busy} onClick={() => connectTo('virtual')}>
              Use the virtual board (development)
            </button>
          )}
        </div>
        <ErrorLine error={act.error} />
      </>
    )
  if (!st) return <p class="t-muted">Reading the board…</p>
  // below level 5 a board computes another owner's address and refuses this version's slot requests
  const old = st.protocol < SLOT_EXPECT_LEVEL
  return (
    <Panel title="Your board" testid="board-admin-state" tone={old || (st.state === 'unlocked' && !st.admin) || st.state === 'damaged' ? 'warn' : 'plain'}>
      {old && (
        <p data-testid="board-old">
          This board runs firmware {st.version}, which can’t be an admin device for this version of Winterlock. Update it to firmware 0.4.0 or later at winterlock.eth.limo/board/, then connect it again.
        </p>
      )}
      {!old && st.state === 'blank' &&
        (props.fresh ? (
          <p>A new or erased board. The board will make a new admin key. Write down its 12 words and key version.</p>
        ) : (
          <p>A new or erased board. Recover your words on it using the original key version.{!props.recovering && " You can also set it up with new words."}</p>
        ))}
      {!old && st.state === 'locked' && <p data-testid="enter-pin">Enter your PIN on the board: left and right change the digit, both held take it.</p>}
      {!old && st.state === 'damaged' && !st.admin && st.key && (
        <p data-testid="board-earlier-member">
          This board was set up as a member’s board, with 24 words, by firmware 0.2.0 or older. It signs nothing now. To use it as your admin device, erase it from its menu (hold both
          buttons), then set it up here, or recover your 12 words on it.
        </p>
      )}
      {!old && st.state === 'damaged' && (st.admin || !st.key) && (
        <p>{BOARD_STORAGE_WARNING}</p>
      )}
      {!old && st.state === 'unlocked' && !st.admin && (
        <p data-testid="board-member">This board is set up as a member’s board, with 24 words. To use it as your admin device, erase it from its menu (hold both buttons), then set it up again here.</p>
      )}
      {!old && st.state === 'unlocked' && st.admin && <p>Reading the board’s admin key…</p>}
      <ErrorLine error={act.error} />
      {act.busy ? (
        <Progress step={act.step} started={act.started} onCancel={act.cancel} />
      ) : (
        <div class="actions">
          {!old && st.state === 'blank' && (
            <>
              {!props.recovering && <button class="btn btn--primary" type="button" data-testid="board-setup" onClick={() => begin('setup')}>
                Set it up as my admin device
              </button>}
              {!props.fresh && (
                <button type="button" class="btn btn--secondary" data-testid="board-recover" onClick={() => begin('recover')}>
                  Recover my 12 words on it
                </button>
              )}
            </>
          )}
          {!old && st.state === 'unlocked' && st.admin && act.error && (
            <button class="btn btn--primary" type="button" onClick={readKey}>
              Read it again
            </button>
          )}
        </div>
      )}
    </Panel>
  )
}

// --- 3: this browser's key into a slot ---

/** The pairing's number and slot (`planPairing`): this owner's list, with the operations its other
 * browsers handed to the relayer (#28), and its state on each chain. A relayer that doesn't answer
 * leaves this browser's list as it is: `unread` says why, and the screen says so. Every slot full
 * and none to replace: the slots, for the member to pick one to replace. */
async function plan(env: ReturnType<typeof useApp>['env'], p: PendingSetup): Promise<(PairingPlan & { unread?: string }) | { full: SlotView[] }> {
  const url = await relayerUrl(env.db)
  const [states, remote] = await Promise.all([
    Promise.all(enabledChains().map(async (c) => readOwner(await ctxFor(env.db, c.id), env.core, p.owner!))),
    relayerOps(url, getAddress(p.owner!)).then(
      (r) => r.operations,
      (e) => new Error(short(e)),
    ),
  ])
  const local = await ops(env.db, p.owner!)
  const list = remote instanceof Error ? local : withRelayerOps(local, p.owner!, remote)
  if (p.wordsMovedIn) {
    if (remote instanceof Error) throw new Error('Check the relayer and try again. Recovery needs the current admin history.')
    if (!sameKey(adminKeyNow(list, p.firstAdmin!, states), p.firstAdmin!))
      throw new Error('The admin key has changed. Pair this browser with the current admin device.')
  }
  if (p.companion && p.recoverPhone) {
    if (remote instanceof Error) throw new Error('Recovery requires the current admin history. Check the relayer and try again.')
    // Slot marks use slot numbers as indices. Keep all three slots until rendering.
    const slots = ownerSlots(list, states)
    if (!slots.some(s => s.key)) throw new Error('No occupied slots for this owner. Check the owner and network before recovering.')
    if (slots.some(s => s.key?.key.toLowerCase() === p.device!.publicKey.toLowerCase()))
      throw new Error('This phone key is already paired. Use its ordinary setup code.')
    if (!p.replaces) return { full: slots }
    const selected = slots.find(s => s.slot === p.replaces!.slot)
    if (!selected?.key || !selected.applied) throw new Error('Wait until the current slot is applied on every network before recovering.')
    if (selected.setting !== p.replaces.setting || selected.key.key !== p.replaces.previous)
      throw new Error('This slot changed. Scan the recovery code again and check the key.')
    const planned = planPairing(list, p.device!.publicKey, p.firstAdmin!, states, selected.slot)
    if (!planned.was || planned.was.key !== selected.key.key || planned.number <= 1 || planned.signer.key !== p.firstAdmin!.key)
      throw new Error('Check the current admin key and confirm all pending operations before replacing the phone.')
    return planned
  }
  try {
    return { ...planPairing(list, p.device!.publicKey, p.firstAdmin!, states, p.replaces?.slot), ...(remote instanceof Error ? { unread: remote.message } : {}) }
  } catch (e) {
    if (e instanceof SlotsFull) return { full: ownerSlots(list, states) }
    throw e
  }
}

interface FirstWallet {
  chain: ChainConfig
  safe: Address
  phone: PhoneKey
}

/** The pairing and the first tree share a QR round trip, but each signature is checked against
 * its own request. Keep the ordinary admin request in the operation log for retries. */
function PairWallet(props: {
  wallet: FirstWallet
  op: OpRecord
  signer: KeyRef
  code: string
  separate: () => void
  finish: (call: AnswerCall, step: (what: string) => void, tree: TreeRecord) => Promise<void>
}) {
  const { chain, safe, phone } = props.wallet
  const [attempt, setAttempt] = useState(0)
  const [reader, setReader] = useState<CompanionPair | null>(null)
  const [progress, setProgress] = useState('')
  const [error, setError] = useState<string | null>(null)
  const [busy, setBusy] = useState(false)
  useEffect(() => {
    let active = true
    let pair: CompanionPair | undefined
    adminWasm().then(({ CompanionPair }) => {
      if (!active) return
      pair = new CompanionPair(props.op.request, phoneRequest(phone, chain.id, safe, 0))
      setReader(pair)
    }).catch((e) => setError(short(e)))
    return () => { active = false; pair?.free() }
  }, [attempt])

  async function complete(pair: CompanionPair) {
    setBusy(true)
    setError(null)
    try {
      const admin = pair.admin()
      const tree = phoneTreeRecord(phone, chain.id, safe, 0, pair.enrollment())
      const got = await readAnswer(admin)
      const wrong = answers(got.read, phone.owner, props.op.number, props.op.op)
      if (wrong) throw new Error(wrong)
      const call = got.call()
      if (!sameKey(call.signer, props.signer)) throw new Error('The pairing was signed by a different admin key.')
      await props.finish(call, setProgress, tree)
    } catch (e) {
      setError(short(e))
      setReader(null)
      setAttempt((n) => n + 1)
      setProgress('')
      setBusy(false)
    }
  }

  function onText(text: string) {
    if (!/^ur:winterlock-companion-paired\//i.test(text.trim())) throw new Error('Scan the animated answer for pairing and enabling payments.')
    const { have, of, done } = JSON.parse(reader!.take(text))
    setProgress(done ? 'Checking both signatures…' : `${have} of ${of || '?'} parts`)
    if (done) void complete(reader!)
    return done
  }

  const qr = reader?.qr()
  return (
    <>
      <Panel title="Pair and enable payments">
        <div class="fold" data-testid="companion-pair-wallet" data-chain={chain.id} data-safe={safe}>
          <p>
            Prepare your personal wallet on <strong>{chain.name}</strong> ({chain.id}). No funds move.
          </p>
          <OwnerAddress address={safe} testid="pair-wallet-address" />
        </div>
        <p class="t-small">Pairing can authorize this phone across networks. These payment keys apply only to the wallet above on {chain.name}.</p>
        <details class="disclosure" data-testid="pair-wallet-details">
          <summary class="disclosure__summary">Signer and signing details</summary>
          <div class="disclosure__body">
            <OwnerAddress address={phone.owner} testid="pair-owner-address" />
            <p class="t-muted t-small">
              Slot {phone.slot} · Admin operation {phone.setting} · Wallet transaction numbers 0–511
            </p>
          </div>
        </details>
        <p>
          On your phone, tap <strong>Scan pairing request</strong>. Compare the wallet address and these five words before approving.
        </p>
        {qr && (
          <div class="qr-box" data-testid="request-qr" data-value={qr}>
            <Qr text={qr} label="Pairing request for the offline phone" />
          </div>
        )}
        <p class="qr-frame__code" data-testid="check-code">
          {props.code}
        </p>
        {!busy && (
          <div class="actions">
            <button type="button" class="btn btn--secondary" data-testid="companion-pair-separate" onClick={props.separate}>
              Pair only (team Safe or older phone)
            </button>
          </div>
        )}
      </Panel>
      {busy ? (
        <p class="t-small" role="status">
          {progress}
        </p>
      ) : (
        reader && <CodeReader key={attempt} what="the phone’s animated answer" onText={onText} progress={progress} testid="answer-reader" />
      )}
      <ErrorLine error={error} />
    </>
  )
}

/** `again`: the slot of this browser's old key, when the owner is the one it had before a forgotten
 * password's delete (ReadAdminKey's `again`). */
export function PairDevice(props: { again?: number } = {}) {
  const { env, reload } = useApp()
  const act = useAction()
  const [p, setP] = useState<PendingSetup | null>(null)
  const [op, setOp] = useState<OpRecord | null>(null)
  const [code, setCode] = useState<string | null>(null)
  const [wallet, setWallet] = useState<FirstWallet | null>(null)
  /** the relayer's list wasn't read (why), or another browser's operation holds this number there */
  const [unread, setUnread] = useState<string | null>(null)
  const [clash, setClash] = useState<string | null>(null)
  /** the pairing is answered, and neither the relayer nor a chain shows it under its number yet */
  const [waiting, setWaiting] = useState<{ number: number; rec: OpRecord; why: string } | null>(null)
  /** every slot holds a key: the member picks one to replace */
  const [full, setFull] = useState<SlotView[] | null>(null)
  /** the trial path (the 12 words made in this browser, which pairs itself): the pairing is signed
   * at once, by the same code as its button, the first time only: once this browser's list holds
   * an operation of this owner, it goes as on the other paths */
  const [auto, setAuto] = useState(false)
  /** the setup's step bar: the pairing is the step at hand */
  const [steps, setSteps] = useState<StepSpec | null>(null)
  /** both keys on the offline phone: the phone is paired, not this browser */
  const [companion, setCompanion] = useState(false)

  useEffect(() => {
    pending(env.db).then((cur) => {
      if (!cur) return
      setCompanion(!!cur.companion)
      setSteps(setupSteps('pair', { intent: cur.intent, newWords: cur.adminDevice === 'browser' && !cur.wordsMovedIn, companion: cur.companion }))
    })
    start()
  }, [])

  /** Plans the pairing and shows its request; `replace`: the slot the member picked to replace. */
  function start(replace?: SlotView) {
    setClash(null)
    setWaiting(null)
    setOp(null)
    setP(null)
    setCode(null)
    setWallet(null)
    setFull(null)
    setAuto(false)
    act.run(async (step) => {
      let cur = await pending(env.db)
      if (!cur?.owner) {
        go('/setup')
        return
      }
      await requireRecoveryOwner(env.db, cur.owner, cur.recoveryOwner)
      if (replace) cur = { ...cur, replaces: { slot: replace.slot, setting: replace.setting, previous: replace.key?.key } }
      if (cur.companion && (!__COMPANION_PHONE__ || cur.adminDevice !== 'phone' || !cur.device || cur.device.seed || cur.adminSeed))
        throw new Error('Restart companion setup with the offline phone.')
      if (!cur.device) {
        const seed = crypto.getRandomValues(new Uint8Array(32))
        const k = await env.core.call<{ publicKey: Uint8Array; keptLeaves: Uint8Array }>('newDeviceKey', { seed, derivation: EVM }, (done, total) => step('Making this browser’s key', { done, total }))
        cur = { ...cur, device: { derivation: EVM, seed: bytesToHex(seed) as Hex, publicKey: bytesToHex(k.publicKey) as Hex, keptLeaves: bytesToHex(k.keptLeaves) as Hex } }
        seed.fill(0)
      }
      await putSetting(env.db, PENDING, cur)
      step('Reading your Winterlock signer on each chain, and its operations at the relayer')
      const planned = await plan(env, cur)
      if ('full' in planned) {
        if (cur.recoverPhone) setP(cur)
        setFull(planned.full)
        return
      }
      const { unread: why, done, ...pl } = planned
      setUnread(why ?? null)
      cur = { ...cur, ...pl }
      await putSetting(env.db, PENDING, cur)
      if (done !== undefined) {
        // this browser's key is in its slot already: the answer was kept before the pairing ended,
        // or the board signed it again. On from the hand-in; nothing is signed again.
        setP(cur)
        await handInThenRecord(cur, pl.number, done, step)
        return
      }
      const verifierF = bytesToHex((await env.core.call<{ verifierF: Uint8Array }>('adminContracts')).verifierF) as Hex
      const o: OpRecord['op'] = { kind: 'set', slot: pl.slot, was: pl.was, key: { verifier: verifierF, key: cur.device!.publicKey } }
      // an earlier try at this same operation keeps its record, with the owner it is planned on now;
      // an unanswered one of another operation is replaced (putOp); one another tab got answered
      // since this one planned refuses it
      const mine = await ops(env.db, cur.owner!)
      const had = mine.find((x) => x.number === pl.number)
      const rec: OpRecord =
        had && JSON.stringify(had.op) === JSON.stringify(o)
          ? { ...had, owner: cur.owner!.toLowerCase(), basis: pl.basis }
          : { owner: cur.owner!.toLowerCase(), number: pl.number, op: o, request: await requestText(cur.owner!, pl.number, o), basis: pl.basis, at: Date.now() }
      // into the list before the admin device sees it
      await putOp(env.db, rec).catch((e) => {
        throw /already another operation/.test(String(e)) ? new Error(`Another tab of yours got operation ${pl.number} signed just now. Close this tab, or pair again: this one gets the next number.`) : e
      })
      // Only a new personal wallet has a known starting nonce. A replacement, an existing
      // Safe or an unknown deployment status goes through the separate enrollment flow.
      if (__COMPANION_PHONE__ && cur.companion && !cur.recoverPhone && !cur.replaces && !props.again && pl.number === 1 && pl.slot === 1 && pl.was === null) {
        const chain = enabledChains().find((c) => [11155111, 421614, 11155420].includes(c.id))
        const safe = soloSafe(cur.owner!)
        const fresh = chain && await ctxFor(env.db, chain.id).then((ctx) => isMade(ctx, safe)).then((made) => !made).catch(() => false)
        if (fresh) {
          setWallet({ chain, safe, phone: { owner: cur.owner!, publicKey: cur.device!.publicKey, slot: pl.slot, setting: pl.number } })
        }
      }
      setOp(rec)
      setCode(await env.core.call<string>('adminCheckCode', { owner: hexToBytes(cur.owner!), slot: pl.slot, key: hexToBytes(cur.device!.publicKey) }))
      setAuto(cur.adminDevice === 'browser' && !cur.wordsMovedIn && !cur.replaces && mine.length === 0)
      setP(cur)
    })
  }

  async function finish(call: AnswerCall, step: (what: string) => void, tree?: TreeRecord) {
    await requireRecoveryOwner(env.db, p!.owner!, p!.recoveryOwner)
    // kept before it is handed on: another tab's answer kept first under this number refuses it
    const rec: OpRecord = { ...op!, signer: call.signer, call: call.call, at: Date.now() }
    try {
      if (tree) assertUnlocked(env.db)
      await putOp(env.db, rec, tree)
    } catch (e) {
      if (!/already another operation/.test(String(e))) throw e
      setClash(`Another tab of yours kept another operation under number ${op!.number} first: this answer is never used. Pair again: it gets the next number.`)
      return
    }
    await handInThenRecord(p!, op!.number, rec, step)
  }

  /** The pairing's answered operation `number` (`rec`; null when only the chains hold it) to the
   * relayer, then this browser's device record. */
  async function handInThenRecord(p: PendingSetup, number: number, rec: OpRecord | null, step: (what: string) => void) {
    await requireRecoveryOwner(env.db, p.owner!, p.recoveryOwner)
    // to the relayer at once, where this owner's other browsers read it before they pick a number
    // (#28). The device record says where this browser's key is, so it is written only once the
    // pairing is the operation under its number (`whoseNumber`: the relayer's list holds it, or a
    // chain past the number shows its key there), as the move drops its words. Another operation
    // there: this one is never used. Neither yet (the relayer away, its list unread, any error
    // before an answer): no record; the screen waits here to ask the relayer again, and a reload
    // comes back here (the answer is in the list: `done`).
    setWaiting(null)
    const d = pairedDevice(p.companion)
    if (rec?.call) {
      const owner = getAddress(p.owner!)
      const chain = enabledChains()[0]
      let whose: Outcome
      try {
        step('Handing the operation to the relayer')
        // with what the relayer lacks below it, which it needs first
        await handInUnsent(env, owner, p.firstAdmin!, chain, { mine: rec })
        step('Reading the relayer’s list')
        whose = await whoseNumber(env, chain, owner, rec, p.firstAdmin!)
      } catch (e) {
        if (e instanceof Stopped) {
          setClash(e.carried ? e.message : `${e.message} Pair again: it is planned on your Winterlock signer as it is now.`)
          return
        }
        if (e instanceof UsedUp) {
          setClash(`${e.message} ${d.it} is not paired. Pair it again: it gets the next number.`)
          return
        }
        if (e instanceof RelayerError && e.status === 409) {
          setClash(`${short(e)} ${d.Its} operation ${number} is never used. Pair it again: it gets the next number.`)
          return
        }
        setWaiting({ number, rec, why: short(e) })
        return
      }
      if (whose.kind === 'other') {
        setClash(
          whose.unsure
            ? `Number ${number} of your Winterlock signer is used up, and operation ${number} didn’t do this. ${d.it} is not paired. Pair it again: it gets the next number.`
            : `Operation ${number} of your Winterlock signer is another operation. ${d.Its} operation ${number} is never used. Pair it again: it gets the next number.`,
        )
        return
      }
      if (whose.kind === 'open') {
        setWaiting({ number, rec, why: 'The relayer doesn’t list it yet.' })
        return
      }
      // the operation under its number is this one; it puts this browser's key in only if the slot
      // holds what it expects when it applies (`outcome`), and the record stands only once the walk
      // shows the key there
      step('Reading your Winterlock signer on each chain, and its operations at the relayer')
      const now = await ownerNow(env, owner)
      const out = outcomeOn(now.remote, now.states, rec, p.firstAdmin!)
      const again = `${d.it} is not paired. Check the slots before pairing again.`
      if (out.kind === 'unchanged') {
        setClash(`${unchangedText(number, rec.op, out.held)} ${again}`)
        return
      }
      const marks = slotMarks(ownerSlots(now.list, now.states), { publicKey: p.device!.publicKey, setting: number })
      if (marks[p.slot! - 1]?.holds !== 'this') {
        if (!walkTo(now.states, p.firstAdmin!, now.list, number).reaches) {
          setWaiting({ number, rec, why: `Your Winterlock signer’s operations below number ${number} can’t all be read yet.` })
          return
        }
        setClash(`Slot ${p.slot} doesn’t hold ${d.its} key from operation ${number}. ${again}`)
        return
      }
    }
    // a key replaced (#39): it stops signing only once each chain has applied this operation, so
    // the relayer sends it now on every chain where the owner is; the home screen shows how far
    if (p.replaces && rec?.call) {
      step('The relayer sends it on each chain where your Winterlock signer is')
      await applyEverywhere(env, getAddress(p.owner!), number).catch(() => {})
    }
    const dev: AdminDeviceRecord = {
      id: 'this',
      kind: 'admin',
      keys: ADMIN_KEYS,
      owner: p.owner!,
      firstAdmin: p.firstAdmin!,
      adminDevice: p.adminDevice,
      txDevice: p.companion ? 'phone' : 'browser',
      ...(p.adminDevice === 'browser' ? { adminSeed: p.adminSeed, adminDerivation: derivation(p.adminDerivation), ...(p.wordsMovedIn ? { wordsMovedIn: true } : {}) } : {}),
      ...(p.companion ? {} : { deviceDerivation: derivation(p.device!.derivation), seed: p.device!.seed, keptLeaves: p.device!.keptLeaves }),
      publicKey: p.device!.publicKey,
      slot: p.slot!,
      setting: number,
      createdAt: Date.now(),
    }
    await requireRecoveryOwner(env.db, dev.owner, p.recoveryOwner)
    await writeStrict(env.db, 'device', [dev])
    await putSetting(env.db, PENDING, null)
    await reload()
    // set up again with the same owner: the old key's slot next, unless this pairing took its place.
    // The route's slot, or the extension's note of the delete when its owner is this one
    const n = props.again ? null : await againNote(env.db)
    const old = props.again ?? (n && n.owner.toLowerCase() === p.owner!.toLowerCase() ? n.slot : undefined)
    if (old && old !== p.slot) return go(`/again-done/${old}`)
    await clearAgain(env.db)
    // on to what the welcome's choice leads to: the wallet, its address to move funds in, or
    // joining a Safe; else the home
    if (p.intent === 'create' || p.intent === 'wallet') {
      const o = await addOwnSafe(env.db, getAddress(p.owner!))
      go(`/safe/${o.chain}/${o.safe}${p.intent === 'wallet' ? '/receive/move' : ''}`)
    } else go(p.intent === 'safe' ? '/join/first' : '/')
  }

  // the device the pairing puts a key in, named in the lines below (#109)
  const device = pairedDevice(companion)
  return (
    <Screen title={companion ? PAIR_PHONE : 'Pair this browser'} back="/setup/key" testid="setup-pair" steps={steps}>
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {full && (
        <Panel title={p?.recoverPhone ? 'Choose the lost phone’s slot' : 'All three slots hold keys'} tone="warn" testid="slots-full">
          {p?.recoverPhone ? (
            <p>Compare the previous key with your records. Choose only the slot of the lost phone. Wait for the replacement on each network before relying on it.</p>
          ) : (
            <p>
              Each slot holds a device key. If you lost a device or no longer use it, {device.its} key can take its place. Check each device’s slot before replacing a key.
            </p>
          )}
          <StopsSigning />
          <div class="actions">
            {full.filter((s) => !p?.recoverPhone || s.key).map((s) => (
              <div class="actions" key={s.slot}>
                <button type="button" class="btn btn--secondary" data-testid={`replace-slot-${s.slot}`} data-key={s.key?.key} onClick={() => start(s)}>
                  Replace the key in slot {s.slot}
                  {s.key || s.setting ? ` (${[s.key ? shortKey(s.key) : '', s.setting ? `operation ${s.setting}` : ''].filter(Boolean).join(', ')})` : ''}
                </button>
                {p?.recoverPhone && <code>{s.key?.key}</code>}
                <SlotTwice slot={s.slot} marks={slotMarks(full)} />
              </div>
            ))}
          </div>
        </Panel>
      )}
      {waiting && p && !clash && (
        <Panel title={`Operation ${waiting.number}: signed, and waiting for the relayer`} tone="warn" testid="pair-waiting">
          <p>
            Your admin key signed operation {waiting.number}: it puts {device.its} key into slot {p.slot}. {device.it} is paired once the relayer holds the operation, where your Winterlock signer’s other devices read it before they pick a number.
          </p>
          <p class="t-muted t-small" data-testid="pair-waiting-why">
            {waiting.why}
          </p>
          <button class="btn btn--primary" type="button" data-testid="pair-ask-again" onClick={() => act.run((step) => handInThenRecord(p, waiting.number, waiting.rec, step))}>
            Ask the relayer again
          </button>
        </Panel>
      )}
      {p && op && !clash && !waiting && wallet && code && (
        <PairWallet wallet={wallet} op={op} signer={p.signer!} code={code} separate={() => setWallet(null)} finish={finish} />
      )}
      {p && op && !clash && !waiting && !wallet && (
        <SignOperation
          key={op.number}
          owner={p.owner!}
          op={op}
          signer={p.signer!}
          firstAdmin={p.firstAdmin!}
          adminDevice={p.adminDevice}
          adminSeed={p.adminSeed}
          adminDerivation={p.adminDerivation}
          phonePrompt={p.companion ? 'On your phone, tap “Scan pairing request” and scan this code. You can enable payments separately when setting up a wallet or joining a Safe.' : undefined}
          title={p.companion ? `Operation ${op.number}: pair the phone’s key in slot ${p.slot}` : auto ? '' : `Operation ${op.number}: slot ${p.slot} holds this browser’s key`}
          what={
            auto ? (
              <p data-testid="pair-auto" data-number={op.number} data-slot={p.slot}>
                Your admin key is in this browser, so it signs at once: it puts this browser’s key into slot {p.slot} of your Winterlock signer.
              </p>
            ) : (
              <>
                <p>Your admin key in this browser signs this operation, and nothing else: it puts this browser’s key into slot {p.slot} of your Winterlock signer:</p>
                <OwnerAddress address={p.owner!} testid="browser-sign-owner" />
                <p class="t-muted t-small">An admin operation counts on every chain where your Winterlock signer is; this one has number {op.number}.</p>
              </>
            )
          }
          auto={auto}
          code={code}
          codeFor={p.companion ? "the phone’s transaction key" : "this browser’s key"}
          boardCheck={`Check on the board: operation ${op.number}, slot ${p.slot}, and the check code below. Then hold both buttons`}
          onSigned={finish}
          onEarlier={async (rec, step, how) => {
            step('Handing the earlier operation to the relayer')
            await keepEarlier(env, p!.firstAdmin!, rec, how)
            start()
          }}
          relearn={false}
        />
      )}
      {p && op && !clash && !waiting && p.replaces && (
        <Panel tone="warn" testid="pair-replaces">
          <p>{device.Its} key takes the place of the key in slot {p.slot}.</p>
          <StopsSigning />
        </Panel>
      )}
      {clash && (
        <Panel title={device.again} testid="pair-clash">
          <p>{clash}</p>
          <button class="btn btn--primary" type="button" data-testid="pair-again" onClick={() => start()}>
            Pair again
          </button>
        </Panel>
      )}
      {p && op && !clash && !waiting && (
        <>
          {unread && (
            <p class="t-muted t-small" data-testid="relayer-unread">
              The relayer’s list of your admin operations wasn’t read: {unread} This number counts only this browser’s operations and your Winterlock signer on each chain, so wait until you’ve joined a Safe before pairing another device.
            </p>
          )}
          {!auto && (
            <p class="t-muted t-small" data-testid="pair-one-at-a-time">
              Pair one device at a time. Join a Safe before you pair the next device so the two requests use different operation numbers.
            </p>
          )}
        </>
      )}
    </Screen>
  )
}
