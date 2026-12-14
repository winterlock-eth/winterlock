// This browser under an AdminOwner, after setup: the owner, its three slots, and the owner's state
// on each chain against its list of admin operations (this browser's and the relayer's). A chain
// that hasn't applied every operation in the list is behind, and the relayer sends them on request
// (#39); one where this browser's slot no longer holds its key, at the setting that put it there,
// has removed this browser.

import { useEffect, useState } from 'preact/hooks'
import { getAddress } from 'viem'
import { useApp } from '../app'
import { type ApplyState, applyOn, ownerList } from '../lib/admin-apply'
import { type OwnerState, catchUp, ownerSlots, readOwner, sameKey } from '../lib/admin-chain'
import { ctxFor, short } from '../lib/chain'
import { type ChainConfig, chainById, enabledChains } from '../lib/chains'
import { type JoinedSafe, addOwnSafe, joinedSafes, watchSafes } from '../lib/admin-join'
import { soloSafe } from '../lib/solo'
import { accountName } from '../lib/wallet-view'
import type { AdminDeviceRecord, OpRecord } from '../lib/db'
import { AddrPic, Chevron, ErrorLine, HASH_WORDS, Panel, Progress, Screen, ShortAddr, Term, go, useAction } from '../ui'
import { OwnerAddress } from './setup'
import { ConnectedSites } from './dapp-ask'
import { WalletConnectPanel } from './walletconnect'
import { ApplyRow, OwnerSlots, SlotHistory } from './slots'
import { FindSafes } from './find-safes'
import { ChainPicker } from './l2'
import { useChainOffer } from './safe-shared'

/** The owner panel's sentences on this browser, in one place (wl-market reads them). */
const TEXTS = {
  /** over the owner's address: the signer the member's Safes list, apart from the slots' keys */
  address: 'Signer address · the one your Safes list',
  /** owner-device, over the slots: where the admin key is, and that it manages the keys in them;
   * data-slot, data-setting, data-admin and data-kept hold the numbers */
  adminKey: {
    browser: 'This browser holds your admin key',
    phone: 'Your phone holds your admin key',
    board: 'Your board holds your admin key',
  } satisfies Record<AdminDeviceRecord['adminDevice'], string>,
  manages: { before: ': it adds and takes out the', term: 'device keys', after: 'below.' },
  deviceKeys: 'Each is the public key of a device that signs for your Winterlock signer, shown short. It isn’t an address: your Safes list only your Winterlock signer’s address, above. Take out the key of a device you lost or no longer use.',
  companion: 'Companion only. Your offline phone holds both keys and signs each transaction. This browser holds no signing key.',
  /** the move to new words, and when it is recommended, for the device that holds the admin key */
  move: 'Move your admin key to new words',
  moveWhen: { phone: '(recommended after your phone’s app data was cleared)', board: '(recommended after your board was set up again from its words)' },
  /** the fold under the slots (owner-device-details): the operation history */
  details: 'Details',
  slot: (slot: number, setting: number) => `This browser’s key is in your Winterlock signer’s slot ${slot}, put there by admin operation ${setting}.`,
  kept: (n: number) =>
    n === 0
      ? 'This browser keeps no signed admin operation.'
      : n === 1
        ? 'This browser keeps 1 signed admin operation, to send it to a chain that hasn’t applied it yet.'
        : `This browser keeps ${n} signed admin operations, to send them to a chain that hasn’t applied them yet.`,
  /** a chain's count of applied operations, under Details (chain-{id}-counter) */
  counter: (chain: string, n: number, behind: number) => `${chain}: ${n} admin operation${n === 1 ? '' : 's'} applied${behind > 0 ? `; ${behind} more signed, not sent here yet` : ''}.`,
  /** on the chain's panel while it is behind */
  behind: (n: number) => (n === 1 ? '1 signed admin operation isn’t sent here yet.' : `${n} signed admin operations aren’t sent here yet.`),
}

export function useAdminDevice(): AdminDeviceRecord {
  const d = useApp().adminDevice
  if (!d) throw new Error('no admin device')
  return d
}

/** What a chain says about this browser's slot. */
export type SlotStatus = 'not-created' | 'waiting' | 'active' | 'removed'

export function slotStatus(dev: AdminDeviceRecord, st: OwnerState): SlotStatus {
  if (!st.exists) return 'not-created'
  const s = st.slots[dev.slot]
  if (s && s.setting === dev.setting && sameKey(s.key, { verifier: s.key.verifier, key: dev.publicKey })) return 'active'
  // the operation that puts this browser in its slot hasn't reached this chain yet
  if (st.counter < dev.setting) return 'waiting'
  // past it, and the slot doesn't hold this key under it: taken out since, or another operation
  // took the number before this browser's reached the relayer
  return 'removed'
}

interface ChainRow {
  chain: ChainConfig
  state?: OwnerState
  error?: string
}

/** The owner's screen: its address, slots and chains, the Safes it joined. The home while it has no
 * Safe, with making the member's own Safe at its top; after that one step away (#/owner, the
 * switcher's "Your Winterlock signer and keys"), led by the member's Safes, each an entry as in the switcher,
 * and making their own Winterlock Wallet only a secondary step. */
export function AdminHome(props: { back?: string }) {
  const { env, earlierOwner } = useApp()
  const dev = useAdminDevice()
  const [rows, setRows] = useState<ChainRow[]>(enabledChains().map((chain) => ({ chain })))
  const [list, setList] = useState<OpRecord[]>([])
  // null while the list is read
  const [safes, setSafes] = useState<JoinedSafe[] | null>(null)

  const readChain = (chain: ChainConfig) =>
    ctxFor(env.db, chain.id)
      .then((ctx) => readOwner(ctx, env.core, dev.owner))
      .then(
        (state) => setRows((rs) => rs.map((r) => (r.chain.id === chain.id ? { chain, state } : r))),
        (e) => setRows((rs) => rs.map((r) => (r.chain.id === chain.id ? { chain, error: short(e) } : r))),
      )

  useEffect(() => {
    ownerList(env, getAddress(dev.owner)).then((l) => setList(l.list))
    joinedSafes(env.db).then(setSafes)
    for (const chain of enabledChains()) void readChain(chain)
  }, [])
  // a Safe renamed in the switcher meanwhile: its new name at once (#145)
  useEffect(() => watchSafes(() => void joinedSafes(env.db).then(setSafes, () => {})), [])

  const answered = list.filter((o) => o.call).length
  const read = rows.every((r) => r.state || r.error)
  const slots = read ? ownerSlots(list, rows.flatMap((r) => (r.state ? [r.state] : []))) : null
  const own = soloSafe(dev.owner)
  // the chains whose list lacks the member's own Safe: the first of them, unless the member picks
  // another where more than one chain is on (the chain picker)
  const missing = enabledChains().filter((c) => !safes?.some((s) => s.chain === c.id && s.safe.toLowerCase() === own.toLowerCase()))
  const [picked, setPicked] = useState<number | null>(null)
  const chain = missing.find((c) => c.id === picked) ?? missing[0] ?? enabledChains()[0]
  const haveOwn = missing.length === 0
  const offer = useChainOffer(chain.id)
  /** The member's own Safe: its address is known before it exists, the same on every chain. */
  async function makeOwn() {
    const o = await addOwnSafe(env.db, dev.owner, chain.id)
    go(`/safe/${o.chain}/${o.safe}`)
  }
  const makeOwnOffer = !haveOwn && !earlierOwner && (
    <>
      <p class="t-small" data-testid="make-own-text" data-free={offer === undefined ? undefined : offer?.freeSetups ? 'yes' : 'no'}>
        {missing.length < enabledChains().length
          ? 'Your Winterlock Wallet has the same address on every network: add it on another one too. Your Winterlock signer is its only signer there as well.'
          : 'Make a Winterlock Wallet: your own wallet, which you use from here. Your Winterlock signer is its only signer.'}
        {offer === undefined ? '' : offer?.freeSetups ? ` On ${chain.name}, creating it is free.` : ' Its address is known at once, so it can receive funds before it exists. Your first transfer creates it.'}
      </p>
      <ChainPicker chains={missing} value={chain.id} onChange={setPicked} whose="wallet" />
      <button type="button" class={`btn ${safes?.length ? 'btn--secondary' : 'btn--primary'}`} data-testid="make-own" onClick={makeOwn}>
        Make my Winterlock Wallet
      </button>
    </>
  )
  // no Safe yet: making the member's own is the next step, at the top
  const first = safes?.length === 0 && !earlierOwner
  // the member's Safes, at the top once there is one
  const safesPanel = (
    <Panel title="Your wallet and Safes" testid="your-safes">
      {safes?.length === 0 && <p class="t-muted t-small">None yet.</p>}
      {!!safes?.length && (
        <ul class="list">
          {safes.map((s) => (
            <li key={`${s.chain}:${s.safe}`}>
              <a class="list-row list-row--link" href={`#/safe/${s.chain}/${getAddress(s.safe)}`} data-testid="joined-safe" data-solo={s.solo ? 'yes' : 'no'} data-safe={getAddress(s.safe)} data-chain={s.chain}>
                {/* the member's own wallet: its badge, as its signer signs with hash-based keys (design/components.css, 40) */}
                <AddrPic address={s.safe} hash={!!s.solo} />
                <span class="list-row__main">
                  <span class="list-row__title">{accountName(!!s.solo, s.name)}</span>
                  <span class="list-row__meta">
                    {chainById(s.chain).name} · <ShortAddr value={s.safe} />
                    {s.solo && <span class="sr-only">, {HASH_WORDS}</span>}
                  </span>
                </span>
                <Chevron />
              </a>
            </li>
          ))}
        </ul>
      )}
      {safes && !first && makeOwnOffer}
      {!earlierOwner && (
        <p>
          <a href="#/join" data-testid="go-join">
            Join a team’s Safe
          </a>
        </p>
      )}
    </Panel>
  )
  const lead = !!safes?.length
  return (
    <Screen title={props.back !== undefined ? 'Your Winterlock signer and keys' : 'Winterlock'} back={props.back} testid="admin-home">
      {first && <Panel testid="make-own-first">{makeOwnOffer}</Panel>}
      {lead && safesPanel}
      {/* the signer's address, labelled as what the Safes list; under it the admin key over the
          three slots' device keys, with the operations that put them there under Details */}
      <Panel title="Your Winterlock signer">
        <div class="addr">
          <span class="addr__label">{TEXTS.address}</span>
          {/* its picture with the cue from the start, before it is on a chain: this app made it */}
          <div class="addr-pic-row">
            <AddrPic address={dev.owner} size={32} hash />
            <OwnerAddress address={dev.owner} />
            <span class="sr-only">{HASH_WORDS}</span>
          </div>
        </div>
        <OwnerSlots
          dev={dev}
          slots={slots}
          onChain={rows.some((r) => r.state?.exists)}
          head={
            <p class="t-small" data-testid="owner-device" data-slot={dev.slot} data-setting={dev.setting} data-admin={dev.adminDevice} data-kept={answered}>
              {dev.txDevice === 'phone' ? (
                TEXTS.companion
              ) : (
                <>
                  <strong>{TEXTS.adminKey[dev.adminDevice]}</strong>
                  {TEXTS.manages.before} <Term tip={TEXTS.deviceKeys}>{TEXTS.manages.term}</Term> {TEXTS.manages.after}
                </>
              )}
            </p>
          }
        />
        <details class="disclosure" data-testid="owner-device-details">
          <summary class="disclosure__summary">{TEXTS.details}</summary>
          <div class="disclosure__body">
            {slots ? <SlotHistory slots={slots} /> : <p class="t-muted t-small">{TEXTS.slot(dev.slot, dev.setting)}</p>}
            <p class="t-muted t-small">
              {dev.txDevice === 'phone' ? `The phone’s transaction key is in slot ${dev.slot}. ` : ''}
              {TEXTS.kept(answered)}
            </p>
            {rows.map(
              (r) =>
                r.state?.exists && (
                  <p key={r.chain.id} class="t-muted t-small" data-testid={`chain-${r.chain.id}-counter`}>
                    {TEXTS.counter(r.chain.name, r.state.counter, catchUp(list, r.state.counter).length)}
                  </p>
                ),
            )}
          </div>
        </details>
        {dev.adminDevice !== 'browser' && dev.txDevice !== 'phone' && (
          <p class="t-small">
            <a href="#/admin-key/move" data-testid="go-move-admin">
              {TEXTS.move}
            </a>{' '}
            <span class="t-muted">{TEXTS.moveWhen[dev.adminDevice]}</span>
          </p>
        )}
      </Panel>
      {dev.adminDevice === 'browser' && (
        <Panel tone="warn" testid="admin-in-browser">
          <p>Your admin key and this browser’s key are in one place: anything that takes over this browser controls your Winterlock signer. Save your 12 words, key version and signer address for recovery. Removing the extension deletes both keys.</p>
          <p data-testid="admin-one-place">
            Keep these words in this browser only, and don’t copy or restore this browser’s profile elsewhere. To add another browser, move the admin key to a phone or the board first.
          </p>
          {dev.wordsMovedIn && (
            <p data-testid="admin-moved-in">
              Your words were moved here, so this browser doesn’t know what they signed before. As the next step, move your admin key to a phone or the board: it makes new words there, and the words you moved here control nothing after that.
            </p>
          )}
          <p>
            <a href="#/admin-key/move" data-testid="go-move-admin">
              Move your admin key to an offline device
            </a>
          </p>
        </Panel>
      )}
      {rows.map((r) => (
        <ChainStatus key={r.chain.id} row={r} dev={dev} list={list} reread={() => readChain(r.chain)} />
      ))}
      {!lead && safesPanel}
      {!earlierOwner && <FindSafes owner={getAddress(dev.owner)} onAdded={() => joinedSafes(env.db).then(setSafes)} />}
      <ConnectedSites />
      <WalletConnectPanel />
      <p class="t-small">
        <a href="#/settings">Settings</a>
      </p>
    </Screen>
  )
}

function ChainStatus(props: { row: ChainRow; dev: AdminDeviceRecord; list: OpRecord[]; reread: () => Promise<void> }) {
  const { env, earlierOwner } = useApp()
  const { chain, state, error } = props.row
  const apply = useAction()
  const [sent, setSent] = useState<ApplyState | null>(null)
  const offer = useChainOffer(chain.id)
  if (error)
    return (
      <Panel title={chain.name} tone="danger" testid={`chain-${chain.id}`}>
        <p class="error">{error}</p>
      </Panel>
    )
  if (!state)
    return (
      <Panel title={chain.name} testid={`chain-${chain.id}`}>
        <p class="t-muted">Reading…</p>
      </Panel>
    )
  const slot = slotStatus(props.dev, state)
  const device = props.dev.txDevice === 'phone' ? 'your phone' : 'this browser'
  const pending = props.list.some((o) => o.call && o.number > state.counter)
  const status = slot === 'active' && pending ? 'behind' : slot
  const free = !!offer?.freeSetups
  const behind = catchUp(props.list, state.counter).length
  const gap = props.list.some((o) => o.call && o.number > state.counter + behind)
  /** The relayer sends the operations this chain lacks (#39), followed until it has applied them. */
  const sendNow = () =>
    apply.run(async (step, signal) => {
      step(`The relayer sends them on ${chain.name}`)
      await applyOn(env, chain, getAddress(props.dev.owner), props.dev.firstAdmin, state.counter + behind, setSent, signal)
      await props.reread()
    })
  return (
    <Panel title={chain.name} tone={status === 'removed' || status === 'behind' ? 'warn' : 'plain'} testid={`chain-${chain.id}`}>
      <p data-testid={`chain-${chain.id}-status`} data-status={status}>
        {status === 'not-created' &&
          (free
            ? 'Your Winterlock signer isn’t on this chain yet. The relayer sets it up, for free here, when you create your Winterlock Wallet or first join a Safe.'
            : 'Your Winterlock signer isn’t on this chain yet. It is created when you first join a Safe here, or send from your Winterlock Wallet.')}
        {status === 'waiting' && `Your Winterlock signer is here, but hasn’t applied operation ${props.dev.setting} yet, which puts ${device}’s key in its slot.`}
        {status === 'active' && `Slot ${props.dev.slot} holds ${device}’s key on ${chain.name}.`}
        {status === 'behind' && `Apply the pending admin operations on ${chain.name} before using ${device} to sign here.`}
        {status === 'removed' && `Slot ${props.dev.slot} no longer holds ${device}’s key on ${chain.name}.`}
      </p>
      {/* how many operations it applied: under the signer's Details; here only what it lacks */}
      {state.exists && gap && (
        <p class="error">Admin operation {state.counter + behind + 1} is missing. Open the browser that requested it and send it to the relayer first.</p>
      )}
      {state.exists && !gap && behind > 0 && (
        <>
          <p class="t-small" data-testid={`chain-${chain.id}-behind`} data-behind={behind}>
            {TEXTS.behind(behind)}
          </p>
          {offer && !free && <p class="t-small">The relayer pays for gas now. Your next transaction through it on {chain.name} repays that cost.</p>}
          {sent && <ApplyRow chain={chain} state={sent} />}
          <ErrorLine error={apply.error} />
          {apply.busy ? (
            <Progress step={apply.step} started={apply.started} onCancel={apply.cancel} />
          ) : earlierOwner ? null : (
            <button type="button" class="btn btn--secondary" data-testid={`apply-now-${chain.id}`} onClick={sendNow}>
              Send them now
            </button>
          )}
        </>
      )}
    </Panel>
  )
}
