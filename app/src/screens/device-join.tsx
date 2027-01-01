// One more device that pays, by two texts copied between two browsers (lib/flat-device-join.ts): "Add a
// device" in the wallet, from Devices that pay (screens/devices.tsx), and "Join a wallet" in the new
// browser, from the welcome's More options; and what a browser shows once its key was removed.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { flatManagerSession } from '../core/flat-manager-client'
import { shownName } from '../lib/account-networks'
import { FLAT_TESTNETS, flatTestnets } from '../lib/flat-networks'
import { JOIN_REFUSED, type Joining, type NewDevice, addDevice, checkJoin, currentJoin, inviteDevice, joinWallet, readAnswer, readInvite } from '../lib/flat-device-join'
import { connectFlat, selectFlatNetwork, stored } from '../lib/flat-owner'
import { noManager } from '../lib/flat-phone'
import { relayerFailed } from '../lib/flat-relay'
import { Refused } from '../lib/keylog'
import { relayerConfigured } from '../lib/own-send'
import { Addr, CopyButton, ErrorLine, HoldButton, Progress, Screen, ScreenFoot, go, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { DEVICE_TEXTS, DEVICES } from './devices'
import { hasLocalWallet } from './intro'
import { OwnManage } from './own-manage'
import { Fact, SECURITY_TEXTS } from './security'
import { JOIN_SETUP } from './side-doors'

type Act = Pick<ReturnType<typeof useAction>, 'step' | 'started' | 'busy' | 'error'>

/** Every sentence of these screens, in one place. */
export const JOIN_TEXTS = {
  // the wallet's side
  add: SECURITY_TEXTS.add,
  addLead: 'On the new device, open Winterlock. Under “More options”, choose “Join a wallet” and paste this code.',
  /** the comparison alone doesn't stop someone who sends their own device's answer and reads its
   * words out: said before it, as the phone says it (android/rust/src/wallet.rs), and beside the code */
  own: 'Whoever has this device can spend everything in this wallet. Add only your own, with its screen in front of you. If someone asks you to do this, for example to help you, don’t add it, even if the eight words match.',
  codeOwn: 'Don’t send this code to anyone. Use it only on your own device.',
  code: 'Your wallet’s code',
  copyCode: 'Copy the code',
  codeNote: 'It works for an hour, until you add or remove another device.',
  answer: 'The new device’s answer',
  answerNote: 'The new device shows it once it has the code. Copy it there and paste it here.',
  next: 'Next',
  compare: 'Check that the new device shows the same eight words. If they differ, don’t add it.',
  adds: 'Adds',
  addsKey: 'A payment key of the new device',
  addsNote: 'It can pay and sign messages for your wallet on its own',
  hold: 'Hold to add this device',
  added: 'The device can pay',
  addedLead: (network: string) => `It pays and signs for your wallet on ${network}, as your other devices do.`,
  making: 'Making a code',
  reading: 'Checking the answer',
  // the new browser's
  join: 'Join a wallet',
  joinLead: 'In the browser that has your wallet, open Security, then “Devices that pay”, and choose “Add a device”. Paste its code here.',
  wallet: (network: string) => `Your wallet on ${network}`,
  same: 'Check that your wallet shows this address. If it doesn’t, stop here.',
  words: 'This browser’s check code',
  wordsNote: 'Your wallet shows these eight words before it adds this browser.',
  mine: 'This browser’s answer',
  copyAnswer: 'Copy the answer',
  mineNote: 'Paste it in your wallet, under its code.',
  waiting: 'Waiting for your wallet to add this browser',
  another: 'Use another code',
  // a browser whose key was removed
  gone: 'This browser can’t pay any more',
  goneLead: (network: string) => `Its key was removed from your wallet on ${network}. Your wallet and its funds are unchanged.`,
  again: 'Join again',
  recheck: 'Check again',
}

/** A text to paste. */
function Paste(props: { label: string; note?: string; value: string; disabled?: boolean; onInput: (v: string) => void; testid: string }) {
  return (
    <label class="field">
      <span class="field__label">{props.label}</span>
      <textarea class="input input--mono" rows={4} spellcheck={false} autocomplete="off" autocapitalize="none" data-testid={props.testid} value={props.value} disabled={props.disabled}
        onInput={e => props.onInput((e.target as HTMLTextAreaElement).value)} />
      {props.note && <span class="field__hint">{props.note}</span>}
    </label>
  )
}

/** A text to copy. */
function Copy(props: { label: string; note: string; value: string; button: string; testid: string }) {
  return (
    <>
      <label class="field">
        <span class="field__label">{props.label}</span>
        <textarea class="input input--mono" rows={4} readOnly spellcheck={false} value={props.value} data-testid={props.testid} />
        <span class="field__hint">{props.note}</span>
      </label>
      <div class="actions"><CopyButton text={props.value} label={props.button} testid={`${props.testid}-copy`} /></div>
    </>
  )
}

/** The wallet's side: its code and the answer to it, then the new device's words and the hold.
 * `own`: the fold for sending the grant from the person's own account, where the build has a relayer. */
export function AddDeviceView(p: {
  chain: number; code: string; answer: string; device?: NewDevice; done?: boolean; holder?: 'phone'; act?: Act
  onAnswer: (v: string) => void; onNext: () => void; onAdd: () => void; own?: ComponentChildren; ownCall?: boolean
}) {
  const T = JOIN_TEXTS
  const network = shownName(p.chain)
  if (p.done) return (
    <Screen title={T.added} testid="device-added">
      <p>{T.addedLead(network)}</p>
      <ScreenFoot><a class="btn btn--primary" href={`#${DEVICES}`} data-testid="devices-back">{DEVICE_TEXTS.back}</a></ScreenFoot>
    </Screen>
  )
  if (p.device) return (
    <Screen title={T.add} back={p.act?.busy ? undefined : DEVICES} testid="device-review">
      <p class="note note--danger" data-testid="device-own">{T.own}</p>
      <p>{T.compare}</p>
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label={DEVICE_TEXTS.code} testid="new-device-code">{p.device.code}</Fact>
          <Fact label={T.adds} note={T.addsNote}>{T.addsKey}</Fact>
          <Fact label={DEVICE_TEXTS.network}>{network}</Fact>
        </dl>
        <dl class="tx-facts__group">
          <Fact label={SECURITY_TEXTS.feeLabel} testid="device-add-fee">{p.ownCall ? SECURITY_TEXTS.feeOwn : SECURITY_TEXTS.feeRelayer}</Fact>
          <Fact label={SECURITY_TEXTS.signed} note={p.ownCall ? SECURITY_TEXTS.signedNoteOwn : SECURITY_TEXTS.signedNote} testid="device-add-signed">{p.holder === 'phone' ? DEVICE_TEXTS.phone : DEVICE_TEXTS.manager}</Fact>
        </dl>
      </div>
      <ErrorLine error={p.act?.error ?? null} />
      {p.own}
      {p.act?.busy ? <Progress step={p.act.step} started={p.act.started} />
        : <ScreenFoot><HoldButton label={T.hold} testid="device-add-hold" onDone={p.onAdd} /></ScreenFoot>}
    </Screen>
  )
  return (
    <Screen title={T.add} back={DEVICES} testid="device-add">
      <p>{T.addLead}</p>
      <p class="note note--danger" data-testid="code-own">{T.codeOwn}</p>
      <Copy label={T.code} note={T.codeNote} value={p.code} button={T.copyCode} testid="join-code" />
      <Paste label={T.answer} note={T.answerNote} value={p.answer} disabled={p.act?.busy} onInput={p.onAnswer} testid="join-answer-entry" />
      <ErrorLine error={p.act?.error ?? null} />
      {p.act?.busy ? <Progress step={p.act.step} started={p.act.started} /> : (
        <ScreenFoot>
          <button type="button" class="btn btn--primary" data-testid="device-add-next" disabled={!p.answer.trim()} onClick={p.onNext}>{T.next}</button>
        </ScreenFoot>
      )}
    </Screen>
  )
}

/** "Add a device", over the wallet's own code. `onAdded`: the list has one more. */
export function AddDevice({ onAdded }: { onAdded: () => void }) {
  const { env } = useWallet()
  const act = useAction()
  const [made, setMade] = useState<{ chain: number; code: string; holder?: 'phone' } | null>(null)
  const [answer, setAnswer] = useState('')
  // what was read, with the answer it was read from: the words shown and the key granted are one
  const [device, setDevice] = useState<NewDevice>()
  const [done, setDone] = useState(false)
  // the relayer didn't send the grant: the way from the own account opens
  const [ownOpen, setOwnOpen] = useState(false)
  const [ownCall, setOwnCall] = useState(false)
  const connect = async () => {
    const { chain, holder } = await stored(env.db)
    if (flatTestnets()) selectFlatNetwork(chain)
    return { chain, holder, local: await connectFlat() }
  }
  const make = () => act.run(async step => {
    step(JOIN_TEXTS.making)
    const { chain, holder, local } = await connect()
    setMade({ chain, holder, code: await inviteDevice(env, local) })
  })
  useEffect(() => { void make() }, [env])
  if (!made) return (
    <Screen title={JOIN_TEXTS.add} back={DEVICES} testid="device-add">
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {act.error && <button type="button" class="btn btn--secondary" onClick={() => void make()}>{DEVICE_TEXTS.again}</button>}
    </Screen>
  )
  return <AddDeviceView {...made} answer={answer} device={device} done={done} act={act} onAnswer={setAnswer} ownCall={ownCall}
    onNext={() => void act.run(async step => {
      step(JOIN_TEXTS.reading)
      setDevice(await readAnswer(env, (await connect()).local, made.code, answer))
    })}
    onAdd={() => void act.run(async step => {
      const { holder, local } = await connect()
      const manager = holder === 'phone' ? noManager : flatManagerSession()
      try {
        await addDevice(env, manager, local, made.code, device!, step)
        setDone(true)
      } catch (e) {
        if (relayerFailed(e)) setOwnOpen(true)
        throw e
      } finally {
        onAdded()
        manager.end()
      }
    })}
    own={relayerConfigured() && device ? (
      <OwnManage open={ownOpen} disabled={act.busy} onCall={deadline => setOwnCall(deadline !== undefined)}
        flow={async (local, step) => {
          const manager = made.holder === 'phone' || local.own === 'check' ? noManager : flatManagerSession()
          try {
            await addDevice(env, manager, local, made.code, device, step)
          } finally {
            manager.end()
          }
        }}
        onDone={() => {
          onAdded()
          setDone(true)
        }} />
    ) : undefined} />
}

/** The new browser's side: the wallet's code, then this browser's answer and what to compare. */
export function JoinView(p: { code: string; joining?: Joining; stale?: boolean; act?: Act; onCode: (v: string) => void; onNext: () => void; onAnother: () => void }) {
  const T = JOIN_TEXTS
  const { joining } = p
  if (!joining || p.stale) return (
    <Screen title={T.join} back="/" testid="join-wallet">
      {p.stale && <p class="note note--pending" data-testid="join-stale">{JOIN_REFUSED.stale}</p>}
      <p>{T.joinLead}</p>
      <Paste label={T.code} value={p.code} disabled={p.act?.busy} onInput={p.onCode} testid="join-code-entry" />
      <ErrorLine error={p.act?.error ?? null} />
      {p.act?.busy ? <Progress step={p.act.step} started={p.act.started} /> : (
        <ScreenFoot>
          <button type="button" class="btn btn--primary" data-testid="join-next" disabled={!p.code.trim()} onClick={p.onNext}>{T.next}</button>
        </ScreenFoot>
      )}
    </Screen>
  )
  return (
    <Screen title={T.join} testid="join-answer" data={{ chain: String(joining.chain) }}>
      <Addr value={joining.safe} picture full label={T.wallet(shownName(joining.chain))} testid="join-safe" />
      <p class="note note--pending">{T.same}</p>
      <Copy label={T.mine} note={T.mineNote} value={joining.answer} button={T.copyAnswer} testid="join-answer-text" />
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label={T.words} note={T.wordsNote} testid="join-words">{joining.code}</Fact>
        </dl>
      </div>
      <Progress step={{ label: T.waiting }} />
      <ErrorLine error={p.act?.error ?? null} />
      <button type="button" class="btn btn--secondary" data-testid="join-another" onClick={p.onAnother}>{T.another}</button>
    </Screen>
  )
}

/** How often the new browser looks for its key on chain. */
const LOOK_MS = 5_000

/** "Join a wallet". `onJoined`: this browser's key is on chain, and the wallet can be read. */
export function JoinWallet({ onJoined }: { onJoined: () => void }) {
  const { env } = useWallet()
  const act = useAction()
  const [code, setCode] = useState('')
  const [joining, setJoining] = useState<Joining>()
  const [stale, setStale] = useState(false)
  // an answer given before, still waiting: shown again. A browser without keys has given none, and has
  // no network yet
  useEffect(() => {
    void act.run(async () => {
      if (!await hasLocalWallet(env.db)) return
      const kept = await connectFlat().then(local => currentJoin(env, local))
      if (kept) setJoining(kept)
    })
  }, [env])
  useEffect(() => {
    if (!joining || stale) return
    let live = true
    let timer: ReturnType<typeof setTimeout>
    const look = async () => {
      // a read that fails is tried again
      const at = await connectFlat().then(local => checkJoin(env, local)).catch(() => 'waiting')
      if (!live) return
      if (at === 'joined') return onJoined()
      if (at === 'stale') return setStale(true)
      timer = setTimeout(look, LOOK_MS)
    }
    timer = setTimeout(look, LOOK_MS)
    return () => {
      live = false
      clearTimeout(timer)
    }
  }, [joining, stale])
  return <JoinView code={code} joining={joining} stale={stale} act={act} onCode={setCode} onAnother={() => setJoining(undefined)}
    onNext={() => void act.run(async step => {
      const { chain } = readInvite(code)
      if (flatTestnets()) {
        if (!FLAT_TESTNETS.includes(chain as never)) throw new Refused(JOIN_REFUSED.unlisted(chain))
        selectFlatNetwork(chain)
      }
      const answered = await joinWallet(env, await connectFlat(), code, step)
      setStale(false)
      setCode('')
      setJoining(answered)
    })} />
}

/** This browser's key is gone from the wallet: what that means, and the way back in. `joined`: it
 * never had the words, and joins again as it did before. */
export function KeyGone(p: { chain: number; safe: Address; joined: boolean; onCheck: () => void }) {
  const T = JOIN_TEXTS
  return (
    <Screen title={T.gone} testid="key-gone">
      <p>{T.goneLead(shownName(p.chain))}</p>
      <Addr value={p.safe} picture full label={DEVICE_TEXTS.own} testid="key-gone-safe" />
      <div class="actions">
        {p.joined ? <button type="button" class="btn btn--primary" data-testid="join-again" onClick={() => go(JOIN_SETUP)}>{T.again}</button>
          : <a class="btn btn--primary" href={`#${DEVICES}`} data-testid="key-gone-devices">{DEVICE_TEXTS.title}</a>}
        <button type="button" class="btn btn--secondary" data-testid="key-gone-check" onClick={p.onCheck}>{T.recheck}</button>
      </div>
    </Screen>
  )
}

/** The play page's samples. */
export const SAMPLE_JOIN: Joining = {
  chain: 11155111, safe: '0x1111111111111111111111111111111111111111', code: 'marble orbit velvet canyon ribbon stadium walnut zebra',
  answer: `winterlock-key-1.${'V0xBMQn3x8Kq2ZbYw5Td'.repeat(40)}`,
}
export const SAMPLE_CODE = `winterlock-join-1.${'AAAAAACqNqcB9m2Kx4Vt'.repeat(6)}`
