// A result, one contract at a time (DESIGN.md): the path down from the address looked up, the
// answer with its findings and exposure slab, the signing picture (public above the line, private
// below), the Safe's key rotation, and the evidence in full behind a disclosure.

import type { Address } from 'viem'
import { actionLabel, actionName, actionReason, methodName } from '../lib/action-text'
import { assessActions } from '../lib/actions'
import { approvalTrace } from '../lib/approval'
import { authorizationInventory } from '../lib/authorization'
import type { Chain } from '../lib/chains'
import * as explain from '../lib/explain'
import { type Finding, accountFindings, safeFindings } from '../lib/findings'
import { nameOf } from '../lib/known'
import { allLimits, exposingCount } from '../lib/model'
import type { AccountReport, AddressReport, OwnerFacts, OwnerReport, SafeReport } from '../lib/types'
import { h } from './dom'
import { SIGNAL_OF_CLASS, SIGNAL_OF_VERDICT, type Signal, blockieEl, keyGlyph, signalEl } from './draw'
import { type Paths, findingMeaning, nestedLine, pathsFor } from './words'

/** Where to get in contact: the contact in the home page's footer, a call or Safe's forum. Not this
 * page's own footer: #contact here would replace the result's hash route. */
const CONTACT = '../#contact'
/** The finding pages, beside this page. */
// a finding page gets the result's route, for its way back
const findingHref = (id: string, back: string) => `findings/${id}.html${back}`

export type View = { kind: 'safe'; report: SafeReport } | { kind: 'account'; report: AccountReport }

interface Step {
  address: Address
  view: View
}

const lower = (a: string) => a.toLowerCase()

function ownerView(o: OwnerReport, chainId: number, block: bigint): View {
  if (o.facts.kind === 'safe') return { kind: 'safe', report: o.facts.report }
  return { kind: 'account', report: { chainId, address: o.address, block, facts: o.facts, class: o.class, balances: null } }
}

/** The steps from the address looked up down `path`, or null if the path leaves the report. */
export function walk(top: AddressReport, path: Address[]): Step[] | null {
  const steps: Step[] = [{ address: top.report.address, view: top }]
  for (const a of path) {
    const here = steps[steps.length - 1].view
    if (here.kind !== 'safe') return null
    const o = here.report.owners.find((x) => lower(x.address) === lower(a))
    if (!o) return null
    steps.push({ address: o.address, view: ownerView(o, here.report.chainId, here.report.block) })
  }
  return steps
}

/** A signer's signal: its class's, red when its private key is published. */
function signerSignal(f: OwnerFacts, c: OwnerReport['class']): Signal {
  return (f.kind === 'key' || f.kind === 'delegated-key') && f.published ? 'private' : SIGNAL_OF_CLASS[c]
}

function signalOf(v: View): Signal {
  return v.kind === 'safe' ? SIGNAL_OF_VERDICT[v.report.verdict.kind] : signerSignal(v.report.facts, v.report.class)
}

function titleOf(v: View): string {
  return v.kind === 'safe' ? explain.verdictTitle(v.report.verdict.kind) : explain.stateLabel(v.report.facts, v.report.class)
}

function short(a: Address): string {
  return explain.shortAddress(a)
}

/** The route of a step: the address looked up, then the owners on the way down. */
function routeOf(chain: Chain, top: Address, path: Address[]): string {
  return `#/${chain.shortName}:${top}${path.map((a) => `/${a}`).join('')}`
}

function copyButton(a: Address): HTMLElement {
  const b = h('button', { type: 'button', class: 'btn btn--secondary copy', 'aria-label': `Copy ${a}` }, 'Copy')
  let timer: number | undefined
  b.addEventListener('click', async () => {
    clearTimeout(timer)
    try {
      await navigator.clipboard.writeText(a)
      b.textContent = 'Copied'
      b.classList.add('is-done')
    } catch {
      b.classList.remove('is-done')
      b.textContent = 'Select it to copy'
    }
    timer = window.setTimeout(() => {
      b.classList.remove('is-done')
      b.textContent = 'Copy'
    }, 1600)
  })
  return b
}

/** A link to a part of the evidence: it opens the disclosure and scrolls there, leaving the
 * route in the address bar as it is. */
function opener(id: string, text: string): HTMLElement {
  const a = h('a', { href: `#${id}` }, text)
  a.addEventListener('click', (e) => {
    e.preventDefault()
    const details = document.getElementById('evidence') as HTMLDetailsElement | null
    if (details) details.open = true
    const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches
    document.getElementById(id)?.scrollIntoView({ behavior: reduce ? 'auto' : 'smooth', block: 'start' })
  })
  return a
}

function source(name: 'Chain' | 'Safe service'): HTMLElement {
  return h('span', { class: 'src' }, name)
}

// --- the path ---

function pathNav(steps: Step[], chain: Chain): HTMLElement {
  const top = steps[0].address
  return h(
    'nav',
    { class: 'path', 'aria-label': 'The way down from the address looked up' },
    h(
      'ol',
      null,
      ...steps.map((s, i) => {
        const here = i === steps.length - 1
        const label = h('span', { class: 'step-text' }, h('span', { class: 'mono' }, short(s.address)), h('span', { class: 'step-title' }, titleOf(s.view)))
        const inner = [signalEl(signalOf(s.view), 18, titleOf(s.view)), blockieEl(s.address, 18), label]
        const path = steps.slice(1, i + 1).map((x) => x.address)
        return h('li', null, here ? h('span', { 'aria-current': 'page', class: 'step' }, ...inner) : h('a', { href: routeOf(chain, top, path), class: 'step' }, ...inner))
      }),
    ),
  )
}

// --- the answer & exposure slab (V-09) ---

function balancesOf(v: View): SafeReport['balances'] {
  return v.report.balances
}

function holds(v: View, chain: Chain): string | null {
  const b = balancesOf(v)
  if (!b) return null
  const parts = [`${explain.amount(b.native, 18)} ${chain.native}`]
  for (const t of b.tokens) if (t.balance !== null && t.balance > 0n) parts.push(`${explain.amount(t.balance, t.token.decimals)} ${t.token.symbol}`)
  return `Holds ${parts.join(' · ')}`
}

function findingsList(fs: Finding[], v: View, chain: Chain, top: Address, path: Address[]): HTMLElement {
  if (fs.length === 0) {
    return h('p', { class: 'none' }, v.kind === 'account' && v.report.class === 'not-known' ? `None on ${chain.name}.` : 'None.')
  }
  const kind = v.kind === 'safe' ? 'safe' : 'account'
  return h(
    'ul',
    { class: 'finds' },
    ...fs.map((f) => {
      const chips = f.items.filter((i) => i.way !== 'modules' && i.way !== 'unofficial-safe' && lower(i.address) !== lower(v.report.address))
      return h(
        'li',
        { 'data-finding': f.id },
        h('a', { href: findingHref(f.id, routeOf(chain, top, path)), class: 'ftitle' }, explain.findingTitle(f.id)),
        h('span', { class: 'fline' }, explain.findingLine(f, v.report.chainId, kind)),
        h('span', { class: 'fmeans t-muted' }, findingMeaning(f)),
        chips.length > 0 &&
          h(
            'span',
            { class: 'chips' },
            // a signer opens on the way down; a Safe the key is an owner of opens as a result of its own
            ...chips.map((i) => h('a', { class: 'chip mono', href: f.id === 'same-key' ? routeOf(chain, i.address, []) : routeOf(chain, top, [...path, ...i.via, i.address]), title: i.address }, blockieEl(i.address, 16), short(i.address))),
          ),
      )
    }),
  )
}

function slabGradeState(kind: SafeReport['verdict']['kind']): 'danger' | 'protected' | 'pending' {
  if (kind === 'exposed') return 'danger'
  if (kind === 'protected') return 'protected'
  return 'pending'
}

/** "Needs 3 of 5 owners". */
function needsText(r: SafeReport): string {
  if (r.threshold < 1) return 'Threshold not read'
  if (r.owners.length === 1) return 'Needs 1 of 1 owner'
  return r.threshold === r.owners.length ? `Needs all ${r.threshold} owners` : `Needs ${r.threshold} of ${r.owners.length} owners`
}

/** A Safe's owners as layers of the slab. An owner that is a Safe shows its own owners and
 * threshold beneath it, as far down as the library read them. */
function slabOwners(r: SafeReport, chain: Chain, top: Address, path: Address[]): HTMLElement {
  return h(
    'ol',
    { class: 'slab__owners', 'aria-label': path.length ? `Owners of ${short(r.address)}` : 'Owners' },
    ...r.owners.map((o) => {
      const here = [...path, o.address]
      const nested = o.facts.kind === 'safe' ? o.facts.report : null
      return h(
        'li',
        { class: 'slab__owner', 'data-state': o.class },
        h(
          'div',
          null,
          h(
            'span',
            { class: 'slab__who' },
            h('a', { class: 'slab__name mono', href: routeOf(chain, top, here), title: o.address }, short(o.address)),
            h('span', { class: 'slab__kind' }, nested ? 'A Safe itself' : explain.signerKind(o.facts)),
            h('span', { class: 'slab__state' }, explain.stateLabel(o.facts, o.class)),
          ),
          nested &&
            h(
              'div',
              { class: 'nested' },
              h('p', { class: 'nested__head' }, h('strong', null, needsText(nested)), h('a', { href: routeOf(chain, o.address, []), 'aria-label': `Check the Safe ${short(o.address)} on its own` }, 'Check it on its own')),
              slabOwners(nested, chain, top, here),
            ),
        ),
      )
    }),
  )
}

function exposureSlab(r: SafeReport, kind: string, title: string, chain: Chain, top: Address, path: Address[]): HTMLElement {
  return h(
    'article',
    { class: 'slab', 'aria-label': 'Exposure slab' },
    h(
      'div',
      { class: 'slab__label' },
      h('span', { class: 'slab__kicker' }, `${kind} · ${chain.name}`),
      h(
        'p',
        { class: `slab__grade state-mark state-mark--${slabGradeState(r.verdict.kind)}` },
        h('span', { class: 'state-mark__bar', 'aria-hidden': 'true' }),
        h('span', null, title),
      ),
      h('span', { class: 'slab__meta' }, 'Owner threshold · ', needsText(r)),
    ),
    r.owners.length > 0 && slabOwners(r, chain, top, path),
  )
}

/** The Safe after path 2: every owner kept, one hash-based owner added, the threshold raised. */
function raisedSlab(r: SafeReport, raised: Paths['raised']): HTMLElement {
  const modules = r.modules.length > 0 || !r.modulesComplete
  return h(
    'article',
    { class: 'slab', 'aria-label': 'After adding a key and raising the threshold' },
    h(
      'div',
      { class: 'slab__label' },
      h('span', { class: 'slab__kicker' }, 'Same Safe · Same address · No key removed'),
      h(
        'p',
        { class: `slab__grade state-mark state-mark--${modules ? 'pending' : 'protected'}` },
        h('span', { class: 'state-mark__bar', 'aria-hidden': 'true' }),
        h('span', null, modules ? 'Needs module review too' : 'Protected by hash-based owners'),
      ),
      h('span', { class: 'slab__meta' }, `Needs ${raised.threshold} of ${raised.owners} owners (was ${r.threshold} of ${r.owners.length})`),
    ),
    h(
      'ol',
      { class: 'slab__owners', 'aria-label': 'Owners after adding a key' },
      ...r.owners.map((o) =>
        h('li', { class: 'slab__owner', 'data-state': o.class }, h('span', { class: 'slab__who' }, h('span', { class: 'mono', title: o.address }, short(o.address)), h('span', { class: 'slab__tag' }, 'Kept'))),
      ),
      h(
        'li',
        { class: 'slab__owner slab__owner--added', 'data-state': 'hash-based' },
        h('span', { class: 'slab__who' }, h('span', { class: 'slab__name' }, 'New hash-based key'), h('span', { class: 'slab__tag' }, 'Added'), h('span', { class: 'slab__state' }, r.owners.some((o) => o.class === 'hash-based') ? 'Hash-based' : 'Must always sign')),
      ),
    ),
  )
}

/** The three ways to change who can sign, each in a sentence or two with the rest folded. */
function pathsSection(r: SafeReport, p: Paths, chain: Chain): HTMLElement {
  return h(
    'section',
    { class: 'paths stack', 'aria-labelledby': 'paths-title' },
    h(
      'div',
      { class: 'stack stack--sm' },
      h('h3', { id: 'paths-title' }, 'Three ways to change who can sign'),
      h('p', { class: 'paths__lead' }, 'Old keys are elliptic-curve keys, also called classical: the kind almost every wallet uses. Hash-based keys are designed to resist quantum computers. What counts is whether the old keys can still sign alone.'),
    ),
    h(
      'ol',
      { class: 'paths__list' },
      ...p.paths.map((x) =>
        h(
          'li',
          { 'data-path': x.id },
          h('div', { class: 'paths__head' }, h('h4', null, x.title), h('span', { class: `state-mark state-mark--${x.state}` }, h('span', { class: 'state-mark__bar', 'aria-hidden': 'true' }), x.outcome)),
          h(
            'div',
            { class: 'paths__body' },
            h('p', null, x.text),
            h(
              'details',
              { class: 'disclosure disclosure--link' },
              h('summary', { class: 'disclosure__summary' }, h('span', { class: 'disclosure__link' }, 'More about this', h('span', { class: 'sr-only' }, `: ${x.title}`))),
              h('div', { class: 'disclosure__body stack stack--sm' }, h('ul', { class: 'plain' }, ...x.more.map((m) => h('li', null, m))), x.id === 'add-and-raise' && raisedSlab(r, p.raised)),
            ),
          ),
        ),
      ),
    ),
    h('p', { class: `note note--${r.modules.length > 0 || !r.modulesComplete ? 'pending' : 'protected'}` }, p.modules),
    h(
      'p',
      { class: 'paths__go' },
      h('a', { href: `https://app.safe.global/settings/setup?safe=${chain.shortName}:${r.address}`, target: '_blank', rel: 'noopener noreferrer' }, 'Open this Safe’s owners in Safe’s app', h('span', { class: 'sr-only' }, ' (new tab)')),
      h('span', { class: 't-muted' }, `Every change is a Safe transaction, signed by ${r.threshold} of today’s owners.`),
    ),
  )
}

function plate(v: View, chain: Chain, top: Address, path: Address[]): HTMLElement {
  const r = v.report
  const isTop = path.length === 0
  const kind =
    v.kind === 'safe'
      ? `Safe${v.report.version ? ` ${v.report.version}${v.report.l2 ? ' (L2)' : ''}` : ''}`
      : explain.accountKind(v.report.facts)
  const sig = signalOf(v)
  const title = titleOf(v)
  const findings = v.kind === 'safe' ? safeFindings(v.report) : accountFindings(v.report)
  const repeated = v.kind === 'safe' && v.report.threshold > 1 && approvalTrace(v.report).singleCredentialQuorums.length > 0
  const links = [opener('evidence', 'The evidence in full'), opener('change', 'What would change this'), h('a', { href: findingHref('cant-see', routeOf(chain, top, path)) }, 'What the check can’t see')]
  const main = h(
    'div',
    { class: 'answer' },
    h('p', { class: 'kick' }, h('span', null, `${kind} · ${chain.name}`), source('Chain'), h('span', { class: 'mono at-block' }, `Block ${r.block.toLocaleString('en-US')}`)),
    h('div', { class: `title sig-${sig}` }, signalEl(sig, 52, title), h('h2', { id: 'verdict' }, title)),
    h('p', { class: 'sentence', id: 'sentence' }, v.kind === 'safe' ? (nestedLine(v.report) ?? explain.verdictLine(v.report)) : explain.accountLine(v.report)),
    repeated && h('p', { class: 'sentence' }, 'One signing key could meet the owner threshold through multiple positions. See the approval paths below.'),
    h(
      'div',
      { class: 'addr' },
      blockieEl(r.address, 36),
      h('span', { class: 'mono full' }, r.address),
      copyButton(r.address),
      h('a', { href: `${chain.explorer}/address/${r.address}`, rel: 'noopener noreferrer' }, 'Explorer'),
      v.kind === 'safe' && h('a', { href: `https://app.safe.global/home?safe=${chain.shortName}:${r.address}`, rel: 'noopener noreferrer' }, 'Safe’s app'),
    ),
    h('h3', { class: 'kick' }, 'Findings'),
    findingsList(findings, v, chain, top, path),
    h('p', { class: 'more' }, ...links),
  )
  const b = balancesOf(v)
  const stake =
    isTop &&
    b &&
    h(
      'aside',
      { class: 'stake' },
      h('p', { class: 'kick' }, 'At stake', source('Chain')),
      h(
        'dl',
        null,
        h('div', null, h('dt', null, chain.native), h('dd', { class: 'mono' }, explain.amount(b.native, 18))),
        ...b.tokens.map((t) => h('div', null, h('dt', null, t.token.symbol), h('dd', { class: 'mono' }, t.balance === null ? 'not read' : explain.amount(t.balance, t.token.decimals)))),
      ),
    )
  const slab = v.kind === 'safe' ? exposureSlab(v.report, kind, title, chain, top, path) : null
  const side = slab || stake ? h('div', { class: 'plate__side stack' }, slab, stake) : null
  return h('section', { class: 'plate', 'aria-labelledby': 'verdict' }, main, side)
}

// --- the signing picture: public above the line, private below ---

interface Column {
  address: Address
  facts: OwnerFacts
  signal: Signal
  label: string
  /** The route to open this signer, or null for the account's own key. */
  href: string | null
}

function column(c: Column, chainId: number): HTMLElement {
  const f = c.facts
  const key = explain.keyKind(f)
  const signs = key !== null
  const atService = f.kind === 'key' && f.nonce === 0 && f.signatures ? exposingCount(f.signatures.byType) : 0
  const who = [blockieEl(c.address, 20), h('span', { class: 'mono' }, short(c.address))]
  return h(
    'li',
    { class: `col${signs ? ' signs' : ''}` },
    h(
      'div',
      { class: 'c-signer' },
      h('span', { class: 'lv-tag' }, 'Public, on the chain'),
      signalEl(c.signal, 30, c.label),
      // a signer with code is a contract account, drawn as a box like the account at the top; a
      // key is not (DESIGN.md, "Five things")
      h(
        'div',
        { class: `s-id${f.kind === 'key' ? '' : ' box'}` },
        c.href ? h('a', { class: 'who', href: c.href, title: c.address }, ...who) : h('span', { class: 'who', title: c.address }, ...who),
        h('span', { class: 'skind' }, explain.signerKind(f)),
        h('span', { class: `sstate sig-${c.signal}` }, c.label),
        h('span', { class: 'snote' }, explain.signerNote(f, chainId)),
      ),
    ),
    h('div', { class: 'c-band' }, h('span', { class: 'lv-tag' }, 'Public, not on the chain'), atService > 0 && h('span', { class: 'sigchip' }, `${atService} ${atService === 1 ? 'signature' : 'signatures'}`, h('span', { class: 'src' }, 'Safe service'))),
    h('div', { class: 'c-line' }),
    h(
      'div',
      { class: 'c-key' },
      h('span', { class: 'lv-tag' }, 'Private'),
      ...(key
        ? [keyGlyph(key.glyph), h('span', { class: 'klabel' }, key.label)]
        : f.kind === 'safe'
          ? [c.href && h('a', { class: 'klabel', href: c.href }, 'Its own owners')]
          : [h('span', { class: 'kstub' }, 'Can’t tell')]),
    ),
  )
}

function picture(v: View, chain: Chain, top: Address, path: Address[]): HTMLElement {
  const r = v.report
  const cols: Column[] =
    v.kind === 'safe'
      ? v.report.owners.map((o) => ({
          address: o.address,
          facts: o.facts,
          signal: signerSignal(o.facts, o.class),
          label: explain.stateLabel(o.facts, o.class),
          href: routeOf(chain, top, [...path, o.address]),
        }))
      : [{ address: r.address, facts: v.report.facts, signal: signerSignal(v.report.facts, v.report.class), label: explain.stateLabel(v.report.facts, v.report.class), href: null }]
  const stake = holds(v, chain)
  const head = h(
    'div',
    { class: 'p-head' },
    h(
      'div',
      { class: `acct${v.kind === 'safe' || v.report.facts.kind !== 'key' ? ' box' : ''}` },
      blockieEl(r.address, 32),
      h('span', { class: 'who' }, h('span', { class: 'mono' }, `${short(r.address)} · this ${v.kind === 'safe' ? 'Safe' : 'account'}`), stake && h('span', { class: 'holds' }, stake)),
    ),
    v.kind === 'safe' &&
      h(
        'span',
        { class: 'jbox' },
        v.report.owners.length === 1
          ? 'Needs 1 of 1'
          : v.report.threshold === v.report.owners.length
            ? `Needs all ${v.report.threshold}`
            : `Needs ${v.report.threshold} of ${v.report.owners.length}`,
      ),
    v.kind === 'account' && h('span', { class: 'own' }, v.report.facts.kind === 'key' || v.report.facts.kind === 'delegated-key' ? 'Its own signer' : 'Signs for a Safe'),
  )
  const fig = h(
    'figure',
    { class: 'picture', 'aria-label': 'Who can sign: public above the line, private below' },
    h(
      'div',
      { class: 'levels', 'aria-hidden': 'true' },
      h('p', { class: 'l-pub' }, h('strong', null, 'Public'), h('span', null, 'On the chain: anyone can read it, and it is kept for good.')),
      h('p', { class: 'l-band' }, h('strong', null, 'Public, not on the chain'), h('span', null, 'Safe’s Transaction Service, sign-ins, permits.')),
      h('p', { class: 'l-line' }),
      h('p', { class: 'l-priv' }, h('strong', null, 'Private'), h('span', null, 'Keys, and the devices that hold them.')),
    ),
    head,
    h('ol', { class: 'cols' }, ...cols.map((c) => column(c, r.chainId))),
  )
  fig.style.setProperty('--n', String(cols.length))
  return h('section', { class: 'who-signs', 'aria-labelledby': 'who-title' }, h('h3', { id: 'who-title' }, 'Who can sign'), fig)
}

// --- the evidence in full ---

function addressLink(chain: Chain, a: Address): HTMLElement {
  return h('a', { href: `${chain.explorer}/address/${a}`, rel: 'noopener noreferrer', class: 'mono' }, a)
}

function named(a: Address): string {
  const n = nameOf(a)
  return n ? `${a} (address label only · ${n})` : a
}

function ownersTable(r: SafeReport, chain: Chain): HTMLElement {
  return h(
    'div',
    { class: 'table-wrap', role: 'region', 'aria-label': 'Owners', tabindex: '0' },
    h(
      'table',
      { class: 'table owners' },
      h('thead', null, h('tr', null, h('th', { scope: 'col' }, 'Owner'), h('th', { scope: 'col' }, 'Kind'), h('th', { scope: 'col' }, 'State'), h('th', { scope: 'col' }, 'Evidence'))),
      h(
        'tbody',
        null,
        ...r.owners.map((o) =>
          h(
            'tr',
            null,
            h('td', { class: 'addr' }, addressLink(chain, o.address)),
            h('td', null, explain.ownerKind(o.facts)),
            h('td', null, h('span', { class: `badge sig-${signerSignal(o.facts, o.class)}`, title: explain.classMeaning(o.class) }, explain.stateLabel(o.facts, o.class))),
            h('td', { class: 'evidence' }, explain.ownerEvidence(o.facts, r.chainId)),
          ),
        ),
      ),
    ),
  )
}

function safeEvidence(r: SafeReport, chain: Chain): Node[] {
  const v = r.verdict
  const out: Node[] = [...explain.verdictText(r).map((t) => h('p', null, t))]
  out.push(h('h4', null, 'Owners'), ownersTable(r, chain))
  out.push(h('h4', { id: 'change' }, 'What would change this'))
  out.push(r.changes.length ? h('ul', { class: 'plain' }, ...r.changes.map((c) => h('li', null, explain.changeText(c, v)))) : h('p', null, 'Nothing the check can name.'))
  if (r.changes.some((c) => c.type === 'replace-owners' || c.type === 'raise-threshold')) {
    out.push(h('p', { class: 'hint' }, 'Check whether the new signer set can meet the threshold without ECDSA.'))
  }
  const extras = h('ul', { class: 'plain' })
  const inventory = authorizationInventory(r)
  const { proxy, singleton, fallbackHandler } = inventory.runtimes
  const codeList = h('ul', { class: 'plain' })
  const runtimeText = {
    matched: 'Runtime matched',
    mismatch: 'Runtime mismatch',
    'no-code': 'No code at this address',
    unread: 'Code could not be read',
    unlisted: 'No matching deployment in the registry',
  }
  function showCode(label: string, entry: typeof proxy | typeof singleton) {
    if (!entry) {
      codeList.append(h('li', null, `${label} · No address set.`))
      return
    }
    const identity = 'name' in entry ? entry.name : undefined
    codeList.append(h('li', null, [label, identity, entry.version, runtimeText[entry.status]].filter(Boolean).join(' · '),
      ' ', addressLink(chain, entry.address)))
  }
  showCode('Proxy', proxy)
  showCode('Singleton', singleton)
  showCode('Fallback handler', fallbackHandler)
  out.push(h('h4', null, 'Contract code'), codeList)
  const threshold = inventory.ownerThreshold
  if (threshold) {
    out.push(h('h4', null, 'Owner threshold'))
    out.push(h('p', null, `Could classical owners alone reach it? ${threshold.classicalAlone}. Could hash-based owners alone reach it? ${threshold.hashBasedAlone}.`))
    out.push(h('p', { class: 'hint' }, 'This counts owner positions. Different addresses can share a signing key. A payment may need extra approvals or use another route.'))
  }
  const { routes, shared, truncated } = inventory.approvals
  const pathText = (path: Address[]) => path.map(short).join(' → ')
  const paths = routes.filter(route => route.reason !== 'ecdsa')
  if (paths.length || shared.length || truncated) {
    out.push(h('h4', null, 'Approval paths'))
    for (const item of shared) {
      const label = { credential: 'Shared signing key', delegate: 'Shared delegate', manager: 'Shared manager key', verifier: 'Shared verifier' }[item.kind]
      out.push(h('p', null, label, ' · ', item.paths.map(pathText).join(' and ')))
    }
    out.push(h('p', { class: 'hint' }, 'Shared code alone gives no extra vote. Separate keys do not establish that different people control them.'))
    const details = h('ul', { class: 'plain' })
    for (const route of paths) {
      const call = route.selector === '0x20c13b0b' ? 'isValidSignature(bytes,bytes)' : route.selector ? 'isValidSignature(bytes32,bytes)' : null
      details.append(h('li', null, [pathText(route.path), call, explain.approvalReason(route.reason)].filter(Boolean).join(' · ')))
      for (const row of route.flat?.rows ?? []) {
        if (row.status === 'empty') continue
        const rights = row.status === 'active' ? [
          row.rights & 1 && 'manage', row.rights & 2 && 'rotate', row.rights & 4 && 'issue',
          row.rights & 8 && 'transactions', row.rights & 16 && 'messages', row.rights & 32 && 'recover',
          !row.inScope && 'outside this Safe’s scope',
        ].filter(Boolean).join(', ') : ''
        details.append(h('li', null, [`Row ${row.row}`, row.status, rights].filter(Boolean).join(' · ')))
      }
    }
    if (truncated) details.append(h('li', null, 'The path limit was reached. Some dependencies may be missing.'))
    out.push(details)
  }
  const listed = r.modules.map(named).join(', ')
  extras.append(h('li', null, listed ? `Modules: ${listed}.` : r.modulesComplete ? 'No module is enabled.' : 'Module list unavailable.'))
  function describeGuard(label: string, slot: typeof inventory.moduleGuard) {
    const status = {
      unsupported: 'This Safe version does not use this slot.',
      unknown: 'Version support is unknown.',
      assigned: 'The rules have not been evaluated.',
      empty: 'None assigned.',
    }[slot.status]
    extras.append(h('li', null, [label, slot.address && named(slot.address), status].filter(Boolean).join(' · ')))
  }
  describeGuard('Transaction guard', inventory.transactionGuard)
  describeGuard('Module guard', inventory.moduleGuard)
  out.push(h('h4', null, 'Modules and guards'), extras)
  const limits = h('ul', { class: 'plain' })
  for (const l of allLimits(r)) limits.append(h('li', null, explain.limitText(l)))
  limits.append(
    h(
      'li',
      null,
      r.service
        ? `Safe’s Transaction Service: read ${r.service.transactions.read} of ${r.service.transactions.total} transactions and ${r.service.messages.read} of ${r.service.messages.total} messages for this Safe, in ${r.service.requests} requests.`
        : r.limits.some((l) => l.type === 'service-unavailable')
          ? 'Safe’s Transaction Service couldn’t be used for this Safe.'
          : 'Safe’s Transaction Service wasn’t needed for this Safe: every owner was settled by the chain.',
    ),
  )
  for (const s of explain.scopeNotes(r.chainId)) limits.append(h('li', null, s))
  out.push(h('h4', null, 'What the check couldn’t see'), limits)
  return out
}

function accountEvidence(r: AccountReport): Node[] {
  const text = explain.accountText(r)
  // the account's text ends with what would change it, when there is something to say
  const change = text.find((t) => t.startsWith('What would change this:'))
  const out: Node[] = text.filter((t) => t !== change).map((t) => h('p', null, t))
  out.push(h('h4', { id: 'change' }, 'What would change this'), h('p', null, change ? change.replace(/^What would change this: /, '') : 'Nothing the check can name.'))
  out.push(h('h4', null, 'What the check couldn’t see'), h('ul', { class: 'plain' }, ...explain.accountScopeNotes(r).map((s) => h('li', null, s))))
  return out
}

function rotation(r: SafeReport): HTMLElement {
  return h(
    'section',
    { class: 'rotation', 'aria-labelledby': 'rotation-title' },
    h('h3', null, 'Key rotation'),
    h('p', null, h('strong', { id: 'rotation-title' }, `${explain.rotationTitle(r.rotation.kind)}.`), ` ${explain.rotationText(r)}`),
  )
}

/** The Safes a key is an owner of, by Safe's Transaction Service; each opens as a result of its own. */
function signsFor(r: AccountReport, chain: Chain, nested: boolean): HTMLElement | null {
  const s = r.signsFor
  const head = h('h3', { id: 'signs-for-title' }, 'Signs for ', source('Safe service'))
  if (!s) {
    // a Safe's key owner, opened on the way down: its other Safes come with a lookup of its own
    if (!nested || (r.facts.kind !== 'key' && r.facts.kind !== 'delegated-key')) return null
    return h('section', { class: 'signs-for', 'aria-labelledby': 'signs-for-title' }, head, h('p', null, h('a', { href: routeOf(chain, r.address, []) }, 'Look up this key on its own'), ' for the other Safes it is an owner of.'))
  }
  let body: Node[]
  if (s.error) body = [h('p', { class: 'hint' }, 'Safe’s Transaction Service didn’t answer, so the Safes this key is an owner of aren’t listed.')]
  else if (s.safes.length === 0) body = [h('p', { class: 'hint' }, `Safe’s Transaction Service lists no Safe on ${chain.name} with this key as an owner.`)]
  else
    body = [
      h(
        'ul',
        { class: 'sf-list' },
        ...s.safes.map((x) => h('li', null, h('a', { class: 'chip mono', href: routeOf(chain, x.address, []), title: x.address }, blockieEl(x.address, 16), short(x.address)), h('span', null, x.owners > 0 ? `A Safe that needs ${x.threshold} of its ${x.owners} owners` : 'A Safe'))),
      ),
      ...(s.total > s.safes.length ? [h('p', { class: 'hint' }, `The first ${s.safes.length} of the ${s.total} Safes the service lists.`)] : []),
    ]
  return h('section', { class: 'signs-for', 'aria-labelledby': 'signs-for-title' }, head, ...body)
}

function actionPanel(report: SafeReport) {
  return h('div', { class: 'actions' },
    h('p', { class: 'hint' }, 'Approval paths at this block. A classical key uses elliptic curves. PQ means post-quantum. No transaction was simulated.'),
    ...assessActions(report).map(result => {
      const gaps = result.routes.some(r => r.state === 'unknown' || r.approval === 'unknown')
      const continuity = { yes: 'Yes', no: 'No', unknown: 'Unknown' }[result.withoutClassical]
      return h('details', { 'data-action': result.action, 'data-state': result.state, 'data-approval': result.approval },
        h('summary', null, h('strong', null, actionName[result.action]), h('span', null, actionLabel(result)),
          gaps && result.approval !== 'unknown' && h('small', null, 'Other routes unresolved')),
        result.state !== 'unavailable' && h('p', null, 'Can approval proceed without new classical signatures? ', h('strong', null, continuity)),
        ...result.routes.map(route => h('p', { class: 'hint' },
          h('strong', null, methodName[route.method] + ' · ' + actionLabel(route)), ' — ', actionReason[route.reason],
          route.guard && h('span', { class: 'mono', title: route.guard }, ' Guard ' + short(route.guard)))),
        report.owners.some(o => o.facts.kind === 'safe') && result.state !== 'unavailable' &&
          h('p', { class: 'hint' }, 'Stored approvals in nested Safes are unknown.'))
    }))
}

/** The result for the address looked up, or for the signer `path` leads to below it. */
export function renderResult(top: AddressReport, path: Address[], chain: Chain): Node[] {
  const steps = walk(top, path)
  if (!steps) return [h('div', { class: 'error', role: 'alert' }, h('p', null, 'That signer isn’t in this result.'), h('p', null, h('a', { href: routeOf(chain, top.report.address, []) }, 'Back to the address looked up')))]
  const v = steps[steps.length - 1].view
  const out: Node[] = []
  if (steps.length > 1) out.push(pathNav(steps, chain))
  out.push(plate(v, chain, top.report.address, path))
  const paths = v.kind === 'safe' ? pathsFor(v.report) : null
  if (v.kind === 'safe' && paths) out.push(pathsSection(v.report, paths, chain))
  const extra: Node[] = [picture(v, chain, top.report.address, path)]
  if (v.kind === 'safe') {
    extra.push(rotation(v.report))
  } else {
    const sf = signsFor(v.report, chain, path.length > 0)
    if (sf) extra.push(sf)
  }
  const folds = h(
    'div',
    { class: 'result-folds' },
    v.kind === 'safe' &&
      h(
        'details',
        { class: 'evidence disclosure', id: 'actions' },
        h(
          'summary',
          { class: 'disclosure__summary' },
          h(
            'span',
            { class: 'evidence__summary' },
            h('span', { class: 'evidence__title' }, 'What can be approved?'),
            h('span', { class: 'evidence__hint' }, 'Payments, settings, messages: for experts'),
          ),
        ),
        h('div', { class: 'disclosure__body' }, actionPanel(v.report)),
      ),
    h(
      'details',
      { class: 'evidence disclosure', id: 'signing' },
      h(
        'summary',
        { class: 'disclosure__summary' },
        h(
          'span',
          { class: 'evidence__summary' },
          h('span', { class: 'evidence__title' }, v.kind === 'safe' ? 'Signing diagram & key rotation' : 'Signing diagram'),
          h('span', { class: 'evidence__hint' }, v.kind === 'safe' ? 'Above and below the line, key history' : 'Public vs private key view'),
        ),
      ),
      h('div', { class: 'disclosure__body stack' }, ...extra),
    ),
    h(
      'details',
      { class: 'evidence disclosure', id: 'evidence' },
      h(
        'summary',
        { class: 'disclosure__summary' },
        h(
          'span',
          { class: 'evidence__summary' },
          h('span', { class: 'evidence__title' }, 'The evidence in full'),
          h('span', { class: 'evidence__hint' }, v.kind === 'safe' ? 'Owners table, modules, limits' : 'Account details, limits'),
        ),
      ),
      h('div', { class: 'disclosure__body evidence__body' }, ...(v.kind === 'safe' ? safeEvidence(v.report, chain) : accountEvidence(v.report))),
    ),
  )
  out.push(folds)
  out.push(
    h('p', { class: 't-small t-muted talk' }, 'Questions about this result? ', h('a', { href: CONTACT }, 'Get in contact'), '. The ', h('a', { href: '../wallet/' }, 'Winterlock wallet'), ' makes hash-based keys for Safes.'),
  )
  return out
}
