// The owner's three slots, and taking a key out of one (#39). A lost or stolen browser's key signs
// for every Safe the owner is in until its slot is emptied: an `empty` operation, signed on the
// admin device as pairing's is, handed to the relayer, and sent by it at once on every chain where
// the owner is (lib/admin-apply.ts). The owner's next transaction through the relayer pays it back.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Hex, getAddress } from 'viem'
import { useApp } from '../app'
import type { AnswerCall } from '../lib/admin'
import { requestText } from '../lib/admin'
import { type ApplyState, type Other, Stopped, UsedUp, applyOn, handInUnsent, keepEarlier, ownerNow } from '../lib/admin-apply'
import { type SlotMark, type SlotView, outcomeOn, ownerSlots, planEmpty, sameKey, shortKey, slotMarks, slotsWith, unchangedText } from '../lib/admin-chain'
import { type ChainConfig, enabledChains } from '../lib/chains'
import { type AdminDeviceRecord, type KeyRef, type OpRecord, ops, putOp } from '../lib/db'
import { RelayerError } from '../lib/relayer'
import { ErrorLine, Panel, Progress, Screen, go, useAction } from '../ui'
import { SignOperation, StopsSigning } from './admin-sign'
import { OwnerAddress } from './setup'

/** "slot 3", "slots 1 and 3", "slots 1, 2 and 3" */
const slotList = (ns: number[]) => (ns.length === 1 ? `slot ${ns[0]}` : `slots ${ns.slice(0, -1).join(', ')} and ${ns[ns.length - 1]}`)

/** The texts about one key in two or more slots (#67), each with the test id it shows under. */
export const TWICE_TEXT = {
  /** slot-{slot}, after the key: a slot holding this browser's key, put there by another operation
   * than its pairing, while other slots hold that key too */
  thisAlso: (also: number[]) => `, also in ${slotList(also)}`,
  /** slot-twice-{slot}: a key in this slot and in the slots `also` */
  twice: (also: number[]) => `This key is also in ${slotList(also)}. Whoever holds it can sign through ${also.length === 1 ? 'either slot' : 'any of them'}: to take it out, empty ${also.length === 1 ? 'both' : 'all three'}.`,
  /** slot-twice-{slot}, in the browser whose key it is while the slot of its pairing holds it:
   * `extra`, the other slots that hold it */
  twiceThis: (pairing: number, extra: number[], phone = false) => {
    const all = slotList([pairing, ...extra].sort((a, b) => a - b))
    return phone
      ? `Your phone’s key is in ${all}. Keep its pairing in slot ${pairing} and remove its copy from ${slotList(extra)}.`
      : `This browser’s key is in ${all}. It can sign through each of them, but this browser was paired into slot ${pairing} only: take its key out of ${slotList(extra)}.`
  },
  /** empty-also: the key the operation takes out is also in the slots `others` */
  emptyAlso: (others: number[]) => `Its key is also in ${slotList(others)}: it can still sign through ${others.length === 1 ? 'that slot until you empty it' : 'those slots until you empty them'} too.`,
  /** empty-also: the key the operation takes out is this browser's, whose pairing put it in `pairing` */
  emptyAlsoThis: (pairing: number, phone = false) =>
    phone
      ? `Your phone’s key stays in slot ${pairing}. Your phone can still sign through that slot.`
      : `It is this browser’s key, which stays in slot ${pairing}, where this browser was paired: this browser goes on signing through that slot.`,
  /** empty-done, the slot emptied and its key still in the slots `others` */
  doneStill: (slot: number, others: number[]) =>
    `Slot ${slot} is empty on every chain where your Winterlock signer is. Its key is still in ${slotList(others)}: empty ${others.length === 1 ? 'that one' : 'those'} too.`,
  /** empty-done, the slot emptied and its key, this browser's, still in `pairing` */
  doneThis: (slot: number, pairing: number, phone = false) =>
    `Slot ${slot} is empty on every chain where your Winterlock signer is. ` +
    (phone ? `Your phone’s key stays in slot ${pairing}.` : `This browser’s key stays in slot ${pairing}, where this browser was paired.`),
  /** empty-done, both of the above: after doneStill */
  doneThisToo: (pairing: number, phone = false) =>
    phone ? `Your phone’s key also stays in slot ${pairing}.` : `This browser’s key also stays in slot ${pairing}, where this browser was paired.`,
  /** empty-next-{slot}: the button that opens the emptying of the next slot holding the key */
  next: (slot: number) => `Take the key out of slot ${slot}`,
}

/** Whether a slot holds this browser's key, at the setting that put it there. */
const isMine = (dev: AdminDeviceRecord, s: SlotView) => !!s.key && s.setting === dev.setting && s.key.key.toLowerCase() === dev.publicKey.toLowerCase()

/** The warning under a slot whose key other slots hold too (#67); `marks` every slot's. */
export function SlotTwice(props: { slot: number; marks: SlotMark[]; phone?: boolean }) {
  const m = props.marks[props.slot - 1]
  if (!m.also.length) return null
  // this browser's key, and its pairing's slot holds it: the other slots are the ones to empty
  const pairing = m.holds === 'this' ? props.slot : m.holds === 'same' ? m.also.find((n) => props.marks[n - 1].holds === 'this') : undefined
  return (
    <p class="t-small error" data-testid={`slot-twice-${props.slot}`} data-also={m.also.join(',')}>
      {pairing ? TWICE_TEXT.twiceThis(pairing, [props.slot, ...m.also].filter((n) => n !== pairing), props.phone) : TWICE_TEXT.twice(m.also)}
    </p>
  )
}

/** Whose key a slot holds, in the slots' picture: this browser's, or the offline phone's where the
 * transaction key is on it; another device's; or none. */
const holdsWord = (holds: SlotMark['holds'], phone: boolean) =>
  holds === 'this' || holds === 'same' ? (phone ? 'your phone’s key' : 'this browser’s key') : holds === 'other' ? 'another device’s key' : 'empty'

/** The slots' picture on the signer's screen: `head` (where the admin key is), and under it, in
 * small ASCII branches, the three slots, each with whose key it holds and that key, short, so a
 * slot's value reads as a device's key, not as the signer's address above it. A slot that holds a
 * key not this browser's own can have it taken out. Which operation put a key there is history, in
 * SlotHistory under the screen's Details. `slots` null while the chains are read. */
export function OwnerSlots(props: { dev: AdminDeviceRecord; slots: SlotView[] | null; onChain: boolean; head: ComponentChildren }) {
  const { dev, slots } = props
  const phone = dev.txDevice === 'phone'
  const marks = slots && slotMarks(slots, dev)
  return (
    <div class="spaced" data-testid="owner-slots">
      {props.head}
      {!slots && <p class="t-muted t-small">Reading…</p>}
      {slots?.map((s, i) => {
        const { holds, also } = marks![s.slot - 1]
        return (
          <div key={s.slot} class="spaced" data-testid={`slot-${s.slot}`} data-holds={holds} data-applied={s.applied ? 'yes' : 'no'} data-key={s.key?.key}>
            <p class="t-small">
              <code class="t-muted" aria-hidden="true">
                {i === slots.length - 1 ? '`--' : '|--'}
              </code>{' '}
              <strong>Slot {s.slot}</strong> · {holdsWord(holds, phone)}
              {s.key && (
                <>
                  {' '}
                  <code data-testid={`slot-key-${s.slot}`}>{shortKey(s.key)}</code>
                </>
              )}
              {holds === 'same' && also.length ? TWICE_TEXT.thisAlso(also) : ''}
              {s.applied ? '' : props.onChain ? '. Not yet on every chain where your Winterlock signer is.' : '. Your Winterlock signer is on no chain yet.'}
            </p>
            <SlotTwice slot={s.slot} marks={marks!} phone={phone} />
            {(holds === 'other' || holds === 'same') && (
              <div class="row">
                <button type="button" class="btn btn--secondary" data-testid={`empty-slot-${s.slot}`} onClick={() => go(`/slot/${s.slot}/${s.key!.key}`)}>
                  Take this key out
                </button>
              </div>
            )}
          </div>
        )
      })}
    </div>
  )
}

/** Under the signer's Details: which operation put each slot's key there, or emptied it. */
export function SlotHistory(props: { slots: SlotView[] }) {
  const set = props.slots.filter((s) => s.setting)
  if (!set.length) return null
  return (
    <p class="t-muted t-small" data-testid="slot-history">
      {set.map((s) => `Slot ${s.slot}: ${s.key ? 'its key put there' : 'emptied'} by operation ${s.setting}.`).join(' ')}
    </p>
  )
}

/** Where else the key a slot's emptying takes out is (#67): `pairing`, the slot this browser's
 * pairing put it in, if it is this browser's key; `others`, the rest. */
interface Elsewhere {
  key: Hex
  pairing?: number
  others: number[]
}

/** `chosen`: the key the member chose to take out on the list of slots (its 32 bytes), if they came
 * from there. */
export function EmptySlot(props: { slot: number; chosen?: Hex }) {
  const { env, adminDevice } = useApp()
  const dev = adminDevice!
  const phone = dev.txDevice === 'phone'
  const owner = getAddress(dev.owner)
  const act = useAction()
  const send = useAction()
  const [op, setOp] = useState<OpRecord | null>(null)
  const [signer, setSigner] = useState<KeyRef | null>(null)
  /** the operation once answered: handed in, then sent on each chain */
  const [answered, setAnswered] = useState<OpRecord | null>(null)
  /** what the slot holds as the operation is planned: the key it takes out */
  const [held, setHeld] = useState<{ key: KeyRef; setting: number } | null>(null)
  /** the other slots that hold that key */
  const [elsewhere, setElsewhere] = useState<Elsewhere | null>(null)
  const [clash, setClash] = useState<string | null>(null)
  const [unread, setUnread] = useState<string | null>(null)
  const [rows, setRows] = useState<{ [chain: number]: ApplyState }>({})

  useEffect(() => {
    start(props.chosen)
  }, [])

  /** `chosen`: the key the member chose; if the slot holds another one now, nothing is signed, and the
   * member looks at the slots again. Signed again from here: the key the slot holds now, which the
   * screen names. */
  function start(chosen?: Hex) {
    setClash(null)
    setHeld(null)
    setElsewhere(null)
    setOp(null)
    setAnswered(null)
    setRows({})
    act.run(async (step) => {
      step('Reading your Winterlock signer on each chain, and its operations at the relayer')
      const { list, states, unread: why } = await ownerNow(env, owner)
      setUnread(why ?? null)
      const all = ownerSlots(list, states)
      const t = all[props.slot - 1]
      if (!t) throw new Error('A slot is 1, 2 or 3.')
      /** the other slots holding `key`, as the walk gives them */
      const elsewhereOf = (key: Hex): Elsewhere => {
        const marks = slotMarks(all, dev)
        const also = slotsWith(all, key, props.slot)
        const pairing = also.find((n) => marks[n - 1].holds === 'this')
        return { key, pairing, others: also.filter((n) => n !== pairing) }
      }
      if (!t.key) {
        // emptied already, but not on every chain: the answered operation is sent, not signed again
        const done = t.setting ? list.find((o) => o.number === t.setting && o.call) : undefined
        if (done && !t.applied) {
          if (done.op.kind === 'empty' && done.op.was) setElsewhere(elsewhereOf(done.op.was.key))
          setAnswered(done)
          void handInAndApply(done)
          return
        }
        throw new Error(`Slot ${props.slot} is empty${t.applied ? ' on every chain where your Winterlock signer is' : ''}.`)
      }
      if (isMine(dev, t)) throw new Error(`Slot ${props.slot} holds ${phone ? 'your phone’s' : 'this browser’s'} own key. Remove it from another paired device.`)
      const pl = planEmpty(list, props.slot, dev.firstAdmin, states)
      // the key the member takes out: the operation expects it in the slot, and changes nothing if
      // the slot holds anything else when it applies. The key the walk gives there, which must be the
      // one the member chose and the one the screen names
      if (!pl.was || !sameKey(pl.was, t.key) || (chosen && chosen.toLowerCase() !== pl.was.key.toLowerCase()))
        throw new Error(`Slot ${props.slot} now holds another key than the one you chose. Look at your slots again: nothing was signed.`)
      setHeld({ key: pl.was, setting: t.setting })
      setElsewhere(elsewhereOf(pl.was.key))
      const o: OpRecord['op'] = { kind: 'empty', slot: props.slot, was: pl.was }
      // an earlier try at this same operation keeps its record (its request may be on a phone), with
      // the owner it is planned on now; an unanswered one of another operation is replaced (putOp)
      const had = (await ops(env.db, owner)).find((x) => x.number === pl.number && !x.call)
      const rec: OpRecord =
        had && JSON.stringify(had.op) === JSON.stringify(o)
          ? { ...had, basis: pl.basis }
          : { owner: owner.toLowerCase(), number: pl.number, op: o, request: await requestText(dev.owner, pl.number, o), basis: pl.basis, at: Date.now() }
      // into the list before the admin device sees it
      await putOp(env.db, rec).catch((e) => {
        throw /already another operation/.test(String(e)) ? new Error(`Another tab of yours got operation ${pl.number} signed just now. Come back: this one gets the next number.`) : e
      })
      setSigner(pl.signer)
      setOp(rec)
    })
  }

  async function signed(call: AnswerCall) {
    const rec = { ...op!, signer: call.signer, call: call.call, at: Date.now() }
    // kept before it is handed on: another tab's answer kept first under this number refuses it
    try {
      await putOp(env.db, rec)
    } catch (e) {
      if (!/already another operation/.test(String(e))) throw e
      setClash(`Another tab of yours kept another operation under number ${rec.number} first: this answer is never used. Sign it again, and it gets the next number.`)
      return
    }
    setAnswered(rec)
    await handInAndApply(rec)
  }

  /** The board signed again an operation this browser asked for before under this number: kept,
   * handed in, then this one is planned again. */
  async function earlier(rec: OpRecord, step: (what: string) => void, how: Other) {
    step('Handing the earlier operation to the relayer')
    await keepEarlier(env, dev.firstAdmin, rec, how)
    start()
  }

  /** To the relayer's list, then sent on every chain where the owner is. */
  function handInAndApply(rec: OpRecord) {
    setRows({})
    return send.run(async (step) => {
      step('Handing the operation to the relayer')
      try {
        // with what the relayer lacks below it, which it needs first
        await handInUnsent(env, owner, dev.firstAdmin, enabledChains()[0], { mine: rec })
      } catch (e) {
        if (e instanceof Stopped) {
          setClash(e.carried ? e.message : `${e.message} Sign it again: it is planned on your Winterlock signer as it is now.`)
          return
        }
        if (e instanceof UsedUp) {
          setClash(`${e.message} Slot ${props.slot} keeps its key there. Sign it again, and it gets the next number.`)
          return
        }
        if (e instanceof RelayerError && e.status === 409) {
          setClash(`Another browser of yours handed in operation ${rec.number} just before this one: this one is never used. Sign it again, and it gets the next number.`)
          return
        }
        throw e
      }
      // it empties the slot only if the slot holds the key it expects when it applies; otherwise it
      // uses up its number on every chain and changes nothing (`outcome`). It is sent either way
      const keeps = `Slot ${props.slot} keeps the key it holds. Sign it again to take that one out: it gets the next number.`
      const now = await ownerNow(env, owner)
      const out = outcomeOn(now.remote, now.states, rec, dev.firstAdmin)
      if (out.kind === 'unchanged') setClash(`${unchangedText(rec.number, rec.op, out.held)} ${keeps}`)
      step('The relayer sends it on each chain where your Winterlock signer is')
      const got = await Promise.all(enabledChains().map((c) => applyOn(env, c, owner, dev.firstAdmin, rec.number, (s) => setRows((r) => ({ ...r, [c.id]: s })), undefined, rec)))
      // done only for this operation: another one under its number, and this one is never used
      const other = got.find((s) => s.kind === 'other')
      if (other?.kind === 'other')
        setClash(
          other.unsure
            ? `${other.reason} Slot ${props.slot} keeps its key there. Sign it again, and it gets the next number.`
            : `${other.reason} This one is never used, and slot ${props.slot} keeps its key there. Sign it again, and it gets the next number.`,
        )
      const unchanged = got.find((s) => s.kind === 'unchanged')
      if (unchanged && !other) setClash(`${unchanged.reason} ${keeps}`)
      const stopped = got.find((s) => s.kind === 'stopped')
      if (stopped && !other && !unchanged) setClash(stopped.reason)
    })
  }

  const chains = enabledChains()
  const done = answered && chains.every((c) => rows[c.id]?.kind === 'applied' || rows[c.id]?.kind === 'not-created')
  return (
    <Screen title={`Take the key out of slot ${props.slot}`} back="/" testid="empty-slot">
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {unread && !answered && (
        <p class="t-muted t-small" data-testid="relayer-unread">
          The relayer’s list of your admin operations wasn’t read: {unread} The relayer sends this operation only once it can read and take it.
        </p>
      )}
      {op && !answered && !clash && (
        <>
          <Panel tone="danger" testid="empty-warning">
            <p>
              Operation {op.number} empties slot {props.slot} of your Winterlock signer
              {held && (
                <span data-testid="empty-held">
                  , which holds key {shortKey(held.key)} (put there by operation {held.setting})
                </span>
              )}
              . Use it for a device you lost or no longer use, or to take a key out of a slot that holds it a second time.
            </p>
            {elsewhere && (elsewhere.pairing || elsewhere.others.length > 0) && (
              <p data-testid="empty-also" data-also={[...(elsewhere.pairing ? [elsewhere.pairing] : []), ...elsewhere.others].sort((a, b) => a - b).join(',')}>
                {elsewhere.pairing ? TWICE_TEXT.emptyAlsoThis(elsewhere.pairing, phone) : ''}
                {elsewhere.pairing && elsewhere.others.length ? ' ' : ''}
                {elsewhere.others.length ? TWICE_TEXT.emptyAlso(elsewhere.others) : ''}
              </p>
            )}
            {(!elsewhere || (!elsewhere.pairing && !elsewhere.others.length)) && <StopsSigning />}
            <p data-testid="empty-admin-key">
              If the lost device also held your admin key, removing its transaction key isn’t enough. Someone with the admin key could add a device or move the admin key. Move your admin key to a secure offline device at once. If someone may have the lost device, also move your funds to Safes with a new signer.
            </p>
          </Panel>
          <SignOperation
            key={op.number}
            owner={dev.owner}
            op={op}
            signer={signer!}
            firstAdmin={dev.firstAdmin}
            adminDevice={dev.adminDevice}
            adminSeed={dev.adminSeed}
            adminDerivation={dev.adminDerivation}
            title={`Operation ${op.number}: slot ${props.slot} is emptied`}
            what={
              <>
                <p>Your admin key in this browser signs this operation, and nothing else: it empties slot {props.slot} of your Winterlock signer:</p>
                <OwnerAddress address={dev.owner} testid="browser-sign-owner" />
              </>
            }
            boardCheck={`Check on the board: operation ${op.number}, slot ${props.slot} emptied. Then hold both buttons`}
            onSigned={signed}
            onEarlier={earlier}
          />
        </>
      )}
      {clash && (
        <Panel title="Sign it again" testid="empty-clash">
          <p>{clash}</p>
          <button class="btn btn--primary" type="button" data-testid="empty-again" onClick={() => start()}>
            Sign it again
          </button>
        </Panel>
      )}
      {answered && !clash && (
        <Panel title={`Operation ${answered.number}: slot ${props.slot} is emptied`} testid="empty-chains">
          {chains.map((c) => (
            <ApplyRow key={c.id} chain={c} state={rows[c.id]} />
          ))}
          <Progress step={send.step} started={send.started} />
          <ErrorLine error={send.error} />
          {!send.busy && !done && (
            <button type="button" class="btn btn--secondary" data-testid="empty-retry" onClick={() => handInAndApply(answered)}>
              Ask the relayer again
            </button>
          )}
          {done && !elsewhere?.pairing && !elsewhere?.others.length && (
            <p data-testid="empty-done">
              Slot {props.slot} is empty on every chain where your Winterlock signer is: its key signs nothing more. <a href="#/">Back</a>
            </p>
          )}
          {done && elsewhere && (elsewhere.pairing || elsewhere.others.length > 0) && (
            <>
              <p data-testid="empty-done" data-still={elsewhere.others.join(',')}>
                {elsewhere.others.length ? TWICE_TEXT.doneStill(props.slot, elsewhere.others) : TWICE_TEXT.doneThis(props.slot, elsewhere.pairing!, phone)}
                {elsewhere.others.length && elsewhere.pairing ? ` ${TWICE_TEXT.doneThisToo(elsewhere.pairing, phone)}` : ''} <a href="#/">Back</a>
              </p>
              {elsewhere.others.length > 0 && (
                <div class="actions">
                  {elsewhere.others.map((n) => (
                    <button class="btn btn--primary" type="button" key={n} data-testid={`empty-next-${n}`} onClick={() => go(`/slot/${n}/${elsewhere.key}`)}>
                      {TWICE_TEXT.next(n)}
                    </button>
                  ))}
                </div>
              )}
            </>
          )}
        </Panel>
      )}
    </Screen>
  )
}

/** One chain's line while the relayer sends an operation there. */
export function ApplyRow(props: { chain: ChainConfig; state?: ApplyState }) {
  const { chain: c, state: s } = props
  return (
    <p class="t-small" data-testid={`apply-${c.id}`} data-status={s?.kind ?? 'asking'}>
      <strong>{c.name}:</strong>{' '}
      {!s && 'asking the relayer…'}
      {s?.kind === 'not-created' && 'your Winterlock signer isn’t here yet. Its first setup here applies this operation with the others.'}
      {s?.kind === 'applied' && 'applied.'}
      {s?.kind === 'unchanged' && 'applied: this operation changed nothing here.'}
      {s?.kind === 'sending' && (s.setup.status === 'sent' ? 'the relayer sent it: waiting for a block.' : 'the relayer sends it shortly.')}
      {s?.kind === 'busy' && `the relayer is asked again shortly (${s.reason.replace(/^The relayer: /, '')}).`}
      {s?.kind === 'refused' && `the relayer didn’t send it: ${s.reason} It goes there with your next setup of a Safe there.`}
      {s?.kind === 'other' && (s.unsure ? s.reason : `${s.reason} This browser’s operation is never used.`)}
      {s?.kind === 'stopped' && s.reason}
      {s?.kind === 'error' && s.reason}
    </p>
  )
}
