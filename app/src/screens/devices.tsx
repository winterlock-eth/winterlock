// Devices that pay, from Security (screens/security.tsx): every browser and phone that can pay from
// the wallet on its network, read from the chain (lib/flat-devices.ts), then one of them on its own
// screen, and its removal, but for this record's own. The chain holds a device's keys and nothing about it: which one is this browser's or this
// wallet's phone's comes from this browser's record, and any other is told by its date and its
// check code.

import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { flatManagerSession } from '../core/flat-manager-client'
import { shownName } from '../lib/account-networks'
import { type ListedDevice, type OtherKeys, type WalletDevices, paysFrom, removeDevice, setUpHere, walletDevices } from '../lib/flat-devices'
import { flatTestnets } from '../lib/flat-networks'
import { NO_WORDS, blockRow, connectFlat, selectFlatNetwork, stored } from '../lib/flat-owner'
import { noManager } from '../lib/flat-phone'
import { relayerFailed } from '../lib/flat-relay'
import { relayerConfigured } from '../lib/own-send'
import { ErrorLine, HoldButton, Progress, Screen, ScreenFoot, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { AddDevice } from './device-join'
import { OwnManage } from './own-manage'
import { Fact, Row, SECURITY_TEXTS } from './security'

export const DEVICES = '/security/devices'
const BASE = DEVICES

const word = (n: number) => `0x${n.toString(16).padStart(64, '0')}` as const
const SAFE = '0x1111111111111111111111111111111111111111'
const SHARED = '0x2222222222222222222222222222222222222222'
const sampleKey = (row: bigint, safe: `0x${string}` = SAFE) =>
  ({ row, stamp: word(1), material: word(1), type: 'leanSphincs160' as const, safe, rights: safe === SAFE ? 24 : 8 })
/** The play page's sample: this browser, a device with a shared Safe's key, and one whose removal
 * isn't finished. */
export const SAMPLE_DEVICES: WalletDevices = {
  chain: 11155111, safe: SAFE,
  devices: [
    { block: 0, mine: true, added: 1_797_000_000, code: 'basket lunar garden evidence island jacket kitten ladder', keys: [sampleKey(blockRow(0))] },
    { block: 1, mine: false, added: 1_797_300_000, code: 'marble orbit velvet canyon ribbon stadium walnut zebra', keys: [sampleKey(blockRow(1)), sampleKey(blockRow(1) + 2n, SHARED)] },
    { block: 2, mine: false, code: 'anchor bridge copper dragon empty forest guitar hammer', keys: [sampleKey(blockRow(2) + 2n, SHARED)] },
  ],
  others: { guardian: false, unknown: 0 },
}

/** Every sentence of these screens, in one place. */
export const DEVICE_TEXTS = {
  title: 'Devices that pay',
  lead: (network: string) => `These devices have payment keys from your wallet on ${network}.`,
  browser: 'This browser',
  phone: 'Your phone',
  other: 'Another device',
  added: (date: string) => `Added ${date}.`,
  undated: 'The date it was added isn’t known here.',
  // a device whose removal isn't finished: its key for the wallet's own Safe is gone
  sharedOnly: 'Its removal isn’t finished: it can’t pay from your wallet, but still has keys for shared Safes.',
  // every key it has is of a type the wallet's manager ended
  nothing: 'Nothing',
  ended: 'It can’t pay: your wallet no longer accepts its type of key.',
  gone: (network: string) => `This wallet’s key in this browser isn’t registered on ${network}. It can’t pay from your wallet there.`,
  none: (network: string) => `No device can pay from your wallet on ${network}.`,
  // a key beside the words' and the devices'
  guardian: (network: string) => `Your wallet on ${network} has a guardian, who can reset it. If you didn’t choose one, someone else may control your wallet: move your funds to a new one.`,
  unknown: (n: number, network: string) => n === 1
    ? `Your wallet on ${network} has a key that Winterlock didn’t set up. If you didn’t add it with another app, someone else may control your wallet: move your funds to a new one.`
    : `Your wallet on ${network} has ${n} keys that Winterlock didn’t set up. If you didn’t add them with another app, someone else may control your wallet: move your funds to a new one.`,
  changed: (network: string) => `The recovery words of your wallet on ${network} were changed since this browser last knew them. If that wasn’t you, someone else controls your wallet: move your funds to a new one.`,
  missing: 'This device isn’t in the list any more.',
  reading: 'Reading the devices',
  again: 'Try again',
  pays: 'Pays from',
  own: 'Your wallet',
  shared: (n: number) => `${n} shared Safe${n === 1 ? '' : 's'}`,
  network: 'Network',
  date: 'Added',
  type: 'Key type',
  types: { leanSphincsF: 'leanSphincs-f', leanSphincs160: 'leanSPHINCS:160-v1' },
  untyped: 'Unknown',
  strange: 'It has a key that Winterlock didn’t set up.',
  code: 'Check code',
  codeNote: 'Winterlock in another browser shows these words for that browser’s own key.',
  remove: 'Remove this device',
  finish: 'Finish removing it',
  removes: 'Removes',
  // what goes, by whether it has a key for the wallet's own Safe and how many for shared ones
  keys: (own: boolean, shared: number) => own
    ? `Its payment key for your wallet${shared ? ` and for ${DEVICE_TEXTS.shared(shared)}` : ''}` : `Its keys for ${DEVICE_TEXTS.shared(shared)}`,
  after: 'It can’t pay or sign for your wallet after this',
  manager: 'Your manager key, in this browser',
  hold: 'Hold to remove this device',
  removed: 'The device is removed',
  removedLead: (network: string) => `It can’t pay or sign for your wallet on ${network} any more.`,
  back: 'Back to your devices',
}

const dated = (seconds: number) => new Date(seconds * 1000).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric' })

/** What the list calls a device. */
export const deviceName = (d: Pick<ListedDevice, 'mine'>, holder?: 'phone') =>
  !d.mine ? DEVICE_TEXTS.other : holder === 'phone' ? DEVICE_TEXTS.phone : DEVICE_TEXTS.browser

/** Why a device in the list can't pay from the wallet's own Safe `safe`, where it can't. */
const cantPay = (d: ListedDevice, safe: Address) =>
  paysFrom(d, safe) ? undefined : isEnded(d) ? DEVICE_TEXTS.ended : DEVICE_TEXTS.sharedOnly
const strange = (d: ListedDevice, safe: Address) => d.keys.every(k => setUpHere(k, safe)) ? undefined : DEVICE_TEXTS.strange
const isEnded = (d: ListedDevice) => d.keys.every(k => k.ended)

/** Who else has a key in the wallet on `chain`, where someone has. */
export const OtherKeysNote = ({ others: { guardian, unknown, changed }, chain }: { others: OtherKeys; chain: number }) => <>
  {unknown > 0 && <p class="note note--danger" data-testid="keys-unknown">{DEVICE_TEXTS.unknown(unknown, shownName(chain))}</p>}
  {changed && <p class="note note--danger" data-testid="keys-changed">{DEVICE_TEXTS.changed(shownName(chain))}</p>}
  {guardian && <p class="note note--pending" data-testid="keys-guardian">{DEVICE_TEXTS.guardian(shownName(chain))}</p>}
</>

/** The list, or the device in `block` of it. */
export function DevicesView({ read, block }: { read: WalletDevices; block?: string }) {
  const T = DEVICE_TEXTS
  const { chain, safe, holder, joined, devices, others } = read
  const network = shownName(chain)
  if (block !== undefined) {
    const d = devices.find(d => String(d.block) === block)
    if (!d) return <Screen title={T.title} back={BASE} testid="device"><p data-testid="device-missing">{T.missing}</p></Screen>
    const own = paysFrom(d, safe)
    const shared = d.keys.filter(k => !k.ended && k.safe !== safe).length
    const { type } = d.keys[0]
    return (
      <Screen title={deviceName(d, holder)} back={BASE} testid="device" data={{ block }}>
        <div class="tx-facts">
          <dl class="tx-facts__group">
            <Fact label={T.pays} testid="device-pays" note={[cantPay(d, safe), strange(d, safe)].filter(Boolean).join(' ') || undefined}>
              {[...(own ? [T.own] : []), ...(shared ? [T.shared(shared)] : [])].join(' and ') || T.nothing}
            </Fact>
            <Fact label={T.network}>{network}</Fact>
            <Fact label={T.date} testid="device-added">{d.added === undefined ? T.undated : dated(d.added)}</Fact>
            <Fact label={T.type}>{type ? T.types[type] : T.untyped}</Fact>
            <Fact label={T.code} note={T.codeNote} testid="device-code">{d.code}</Fact>
          </dl>
        </div>
        {!d.mine && !joined && (
          <ScreenFoot>
            <a class="btn btn--secondary" href={`#${BASE}/${block}/remove`} data-testid="device-remove">{own || isEnded(d) ? T.remove : T.finish}</a>
          </ScreenFoot>
        )}
      </Screen>
    )
  }
  return (
    <Screen title={T.title} back="/security" testid="devices" data={{ chain: String(chain) }}>
      {!devices.some(d => d.mine && paysFrom(d, safe)) && <p class="note note--pending" data-testid="device-gone">{T.gone(network)}</p>}
      <OtherKeysNote others={others} chain={chain} />
      <p>{devices.length ? T.lead(network) : T.none(network)}</p>
      <ul class="list" data-testid="device-list">
        {devices.map(d => (
          <Row key={d.block} row={{
            id: `device-${d.block}`, title: deviceName(d, holder), href: `${BASE}/${d.block}`,
            meta: [d.added === undefined ? T.undated : T.added(dated(d.added)), cantPay(d, safe), strange(d, safe)].filter(Boolean).join(' '),
          }} />
        ))}
      </ul>
      {joined ? <p class="t-small t-muted" data-testid="devices-elsewhere">{NO_WORDS}</p>
        : <ScreenFoot><a class="btn btn--primary" href={`#${BASE}/add`} data-testid="device-add-go">{SECURITY_TEXTS.add}</a></ScreenFoot>}
    </Screen>
  )
}

/** A device's removal: what goes and on which network, then the hold; `done` once the chain has it.
 * `act`: the removal as it runs, or why it stopped, after which the hold goes on where it was.
 * `own`: the fold for sending it from the person's own account, where the build has a relayer;
 * `ownCall`: it shows a prepared call, so the lines say that the account that sends it pays. */
export function RemoveView({ read, block, act, done, onRemove, own, ownCall }: {
  read: WalletDevices; block: string; act?: Pick<ReturnType<typeof useAction>, 'step' | 'started' | 'busy' | 'error'>; done?: boolean; onRemove: () => void
  own?: ComponentChildren; ownCall?: boolean
}) {
  const T = DEVICE_TEXTS
  const { chain, safe, holder, devices } = read
  const network = shownName(chain)
  if (done) return (
    <Screen title={T.removed} testid="device-removed" data={{ block }}>
      <p>{T.removedLead(network)}</p>
      <ScreenFoot><a class="btn btn--primary" href={`#${BASE}`} data-testid="devices-back">{T.back}</a></ScreenFoot>
    </Screen>
  )
  const d = devices.find(d => String(d.block) === block)
  if (!d || d.mine || read.joined) return <DevicesView read={read} block={block} />
  return (
    <Screen title={SECURITY_TEXTS.remove} back={act?.busy ? undefined : `${BASE}/${block}`} testid="device-removal" data={{ block }}>
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label={T.removes} note={T.after} testid="removal-keys">{T.keys(paysFrom(d, safe) || isEnded(d), d.keys.filter(k => k.safe !== safe).length)}</Fact>
          <Fact label={T.network} testid="removal-network">{network}</Fact>
          <Fact label={T.date}>{d.added === undefined ? T.undated : dated(d.added)}</Fact>
          <Fact label={T.code}>{d.code}</Fact>
        </dl>
        <dl class="tx-facts__group">
          <Fact label={SECURITY_TEXTS.feeLabel} testid="removal-fee">{ownCall ? SECURITY_TEXTS.feeOwn : SECURITY_TEXTS.feeRelayer}</Fact>
          <Fact label={SECURITY_TEXTS.signed} note={ownCall ? SECURITY_TEXTS.signedNoteOwn : SECURITY_TEXTS.signedNote} testid="removal-signed">{holder === 'phone' ? T.phone : T.manager}</Fact>
        </dl>
      </div>
      <ErrorLine error={act?.error ?? null} />
      {own}
      {act?.busy ? <Progress step={act.step} started={act.started} />
        : <ScreenFoot><HoldButton label={T.hold} tone="danger" testid="removal-hold" onDone={onRemove} /></ScreenFoot>}
    </Screen>
  )
}

/** The wallet's (browser-wallet.tsx): read from its network each time it opens, and again after a
 * removal, also one that stopped halfway. */
export default function Devices({ path }: { path: string }) {
  const { env } = useWallet()
  const act = useAction()
  const removal = useAction()
  const [read, setRead] = useState<WalletDevices | null>(null)
  // the device whose removal was last started, and whether it is done
  const [last, setLast] = useState<{ block: string; done?: true } | null>(null)
  // the relayer didn't send a removal: the way from the own account opens
  const [ownOpen, setOwnOpen] = useState(false)
  const [ownCall, setOwnCall] = useState(false)
  const stale = useRef(false)
  const [block, action] = path.split('/').slice(3)
  const load = () => act.run(async step => {
    step(DEVICE_TEXTS.reading)
    const { chain } = await stored(env.db)
    // Security opens without the wallet being read, so the network may not be chosen yet.
    if (flatTestnets()) selectFlatNetwork(chain)
    setRead(await walletDevices(env, await connectFlat()))
  })
  const remove = () => removal.run(async step => {
    const d = read!.devices.find(d => String(d.block) === block)!
    setLast({ block })
    const manager = read!.holder === 'phone' ? noManager : flatManagerSession()
    try {
      await removeDevice(env, manager, await connectFlat(), d, step)
      setLast({ block, done: true })
    } catch (e) {
      if (relayerFailed(e)) setOwnOpen(true)
      throw e
    } finally {
      stale.current = true
      manager.end()
    }
  })
  /** The same removal for the person's own account (own-manage.tsx): signed here, handed out, and
   * found on the chain once their account has sent it. A look at the chain needs no manager key. */
  const ownFold = relayerConfigured() ? (
    <OwnManage open={ownOpen} disabled={removal.busy} onCall={deadline => setOwnCall(deadline !== undefined)}
      flow={async (local, step) => {
        const d = read!.devices.find(d => String(d.block) === block)!
        const manager = read!.holder === 'phone' || local.own === 'check' ? noManager : flatManagerSession()
        try {
          await removeDevice(env, manager, local, d, step)
        } finally {
          manager.end()
        }
      }}
      onDone={() => {
        stale.current = true
        setLast({ block, done: true })
      }} />
  ) : undefined
  useEffect(() => { void load() }, [env])
  // The list as it was serves the removal's own screen until it is left.
  useEffect(() => {
    if (action === 'remove' || block === 'add' || !stale.current) return
    stale.current = false
    setLast(null)
    setRead(null)
    void load()
  }, [action, block])
  if (block === 'add') return <AddDevice onAdded={() => { stale.current = true }} />
  if (read && block && action === 'remove') return (
    <RemoveView read={read} block={block} act={removal.busy || last?.block === block ? removal : undefined} done={last?.block === block && last.done}
      onRemove={() => void remove()} own={ownFold} ownCall={ownCall} />
  )
  if (read) return <DevicesView read={read} block={block} />
  return (
    <Screen title={DEVICE_TEXTS.title} back="/security" testid="devices">
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {act.error && <button type="button" class="btn btn--secondary" data-testid="devices-again" onClick={() => void load()}>{DEVICE_TEXTS.again}</button>}
    </Screen>
  )
}
