// The site bar (#181; design/components.css, 48): the site in the active tab of the panel's window
// (lib/site-here.ts), while it is connected (lib/dapp-ext.ts, sites). "Connected" over its host,
// cut at its start by the bar's CSS so a lookalike can't hide its real ending; Disconnect, one tap;
// under them the account the site sees, its picture and its name as the switcher names it, and the
// network's mark and name. Where that account isn't the one on screen, its line opens that
// account's home (Q36). Nothing for a site that isn't connected (Q32). The screen places it
// (ui.tsx, Screen): under the screen bar or at the screen's foot, as the play page's setting says
// while the two are compared (lib/site-here.ts, barPlace).

import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { barName } from '../lib/account-menu'
import { joinedSafes } from '../lib/admin-join'
import { type NetMark, chainById, netMarkOf } from '../lib/chains'
import { type Chosen, currentSafe, watchChosen } from '../lib/current'
import { type Site, disconnect, sites, watchSites } from '../lib/dapp-ext'
import { type SitePlace, activeSite, watchActiveSite } from '../lib/site-here'
import { isSoloSafe } from '../lib/solo'
import { AddrPic, Chevron, HASH_WORDS, NetworkMark, SiteSlot } from '../ui'
import { useSafeNames } from './switcher'

/** The bar's words, in one place for the wording read. */
export const TEXTS = {
  /** the bar's name for a screen reader */
  region: 'Connected site',
  label: 'Connected',
  disconnect: 'Disconnect',
  disconnectName: (host: string) => `Disconnect ${host}`,
  /** for a screen reader, around the account's line: "Sees Winterlock Wallet on Sepolia" */
  sees: 'Sees ',
  on: ' on ',
  /** after the line, where it opens another account's home */
  switchTo: '. Switch to it',
  /** said in a polite live region as the bar goes */
  disconnected: (host: string) => `${host} disconnected`,
}

/** A site's host as the bar shows it: no scheme and no path, the port where it has one. The
 * browser gives a host in other scripts as punycode, and so does the bar. */
export function hostOf(origin: string): string {
  try {
    return new URL(origin).host || origin
  } catch {
    return origin
  }
}

/** Whether the bar may stand on the screen at `hash` (location.hash): not over a site's request,
 * which decides for one account, nor on the join screens, where a Safe is added, nor on the screens
 * whose foot is what they are for, a transaction to sign, Send and its review and the batch, which
 * show it once they have read. Any other screen with a foot of its own hides it too (ui.tsx). */
export const siteBarShown = (hash: string) =>
  hash !== '#/dapp' && hash !== '#/join' && !hash.startsWith('#/join/') && !/^#\/safe\/[^/]+\/[^/]+\/(tx|send|batch)(\/|$)/.test(hash)

/** The account on screen: the one a Safe's screens are for (#/safe/<chain>/<address>/…), else the
 * chosen one, which the home shows. */
export function accountOnScreen(hash: string, chosen: Chosen | null): Chosen | null {
  const m = /^#\/safe\/(\d+)\/(0x[0-9a-fA-F]{40})(\/|$)/.exec(hash)
  return m ? { chain: Number(m[1]), safe: getAddress(m[2]) } : chosen
}

/** What the bar says of a connected site. */
export interface BarSite {
  origin: string
  host: string
  chain: number
  safe: Address
  /** the account as the switcher names it: "Winterlock Wallet", "Safe: Treasury", "Safe" */
  name: string
  network: string
  mark: NetMark | null
  /** the member's own Winterlock Wallet: its picture takes the badge */
  own: boolean
  /** not the account on screen: its line opens that account's home */
  other: boolean
}

/** The bar's facts for `site`, the member's `owner`, the name the member gave the site's Safe and
 * the account on screen. */
export function barSite(site: Site, owner: Address, name: string | undefined, onScreen: Chosen | null): BarSite {
  const safe = getAddress(site.safe)
  return {
    origin: site.origin,
    host: hostOf(site.origin),
    chain: site.chain,
    safe,
    name: barName({ chain: site.chain, safe, name }, owner),
    network: chainById(site.chain).name,
    mark: netMarkOf(site.chain),
    own: isSoloSafe(safe, owner),
    other: !onScreen || onScreen.chain !== site.chain || !isAddressEqual(onScreen.safe, safe),
  }
}

/** The bar for `site`, at `place`: the site and Disconnect, then the account it sees, a link to its
 * home where it isn't the account on screen. */
export function SiteBarView(props: { site: BarSite; place: SitePlace; onDisconnect: () => void }) {
  const s = props.site
  const words = (
    <>
      <AddrPic address={s.safe} size={24} hash={s.own} />
      <span class="site-bar__name">
        <span class="sr-only">{TEXTS.sees}</span>
        {s.name}
      </span>
      <span class="site-bar__network" data-testid="site-bar-network" data-chain={String(s.chain)}>
        <span aria-hidden="true">·</span>
        <span class="sr-only">{TEXTS.on}</span>
        <NetworkMark mark={s.mark} tip={s.network} />
        {s.network}
      </span>
      {s.own && <span class="sr-only">, {HASH_WORDS}</span>}
    </>
  )
  return (
    <section class={`site-bar site-bar--${props.place} stratum--night stratum--grain`} aria-label={TEXTS.region} data-testid="site-bar" data-origin={s.origin} data-place={props.place}>
      <p class="site-bar__site">
        <span class="site-bar__label">{TEXTS.label}</span>{' '}
        <span class="site-bar__host" title={s.origin} data-testid="site-bar-host">
          <bdi dir="ltr">{s.host}</bdi>
        </span>
      </p>
      <button type="button" class="btn btn--secondary site-bar__disconnect" aria-label={TEXTS.disconnectName(s.host)} data-testid="site-bar-disconnect" onClick={props.onDisconnect}>
        {TEXTS.disconnect}
      </button>
      {s.other ? (
        <a class="site-bar__account" href={`#/safe/${s.chain}/${s.safe}`} data-testid="site-bar-account" data-other="yes" data-safe={s.safe}>
          {words}
          <Chevron class="site-bar__chevron" />
          <span class="sr-only">{TEXTS.switchTo}</span>
        </a>
      ) : (
        <p class="site-bar__account" data-testid="site-bar-account" data-other="no" data-safe={s.safe}>
          {words}
        </p>
      )}
    </section>
  )
}

/** The bar as the screen places it (ui.tsx, SiteSlot), kept current: the active tab's site, the
 * connected sites, the screen and the account chosen. With no connected site in the active tab, only
 * the live region that says a site was disconnected. */
export function SiteBar() {
  const app = useApp()
  const slot = useContext(SiteSlot)
  const names = useSafeNames()
  const [origin, setOrigin] = useState(activeSite)
  const [list, setList] = useState<Site[] | null>(null)
  const [n, setN] = useState(0)
  const [hash, setHash] = useState(location.hash)
  const [chosen, setChosen] = useState<Chosen | null>(null)
  const [said, setSaid] = useState('')
  useEffect(() => {
    const on = () => setHash(location.hash)
    addEventListener('hashchange', on)
    const stops = [watchActiveSite(() => setOrigin(activeSite())), watchSites(() => setN((x) => x + 1)), watchChosen(setChosen)]
    // a change between the first render and these watchers told no one
    setOrigin(activeSite())
    return () => {
      removeEventListener('hashchange', on)
      for (const f of stops) f()
    }
  }, [])
  useEffect(() => {
    let live = true
    sites(app.env.db).then(
      (l) => live && setList(l),
      () => {},
    )
    return () => {
      live = false
    }
  }, [n])
  useEffect(() => {
    let live = true
    joinedSafes(app.env.db)
      .then((l) => currentSafe(app.env.db, l))
      .then(
        (c) => live && setChosen(c),
        () => {},
      )
    return () => {
      live = false
    }
  }, [hash])
  const owner = app.adminDevice ? getAddress(app.adminDevice.owner) : null
  const site = origin ? list?.find((s) => s.origin === origin) : undefined
  const told = (
    <span class="sr-only" aria-live="polite">
      {said}
    </span>
  )
  if (!slot || !owner || !site || !siteBarShown(hash)) return told
  const s = barSite(site, owner, names(site.chain, site.safe), accountOnScreen(hash, chosen))
  const off = () =>
    disconnect(app.env.db, s.origin).then(
      () => setSaid(TEXTS.disconnected(s.host)),
      () => {},
    )
  return (
    <>
      <SiteBarView site={s} place={slot.place} onDisconnect={off} />
      {told}
    </>
  )
}
