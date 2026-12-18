// A site's host as the site bar shows it (screens/site-bar.tsx, #181): the host the browser gives for
// the tab's origin, never a path, split into its subdomains, which the bar cuts at their start where
// the host would take more than two lines (cutSub), and its registrable domain (eTLD+1), which it
// never cuts, as Chrome elides an origin. The registrable domain is found by the Public Suffix List, as browsers find it:
// its rules come with the app (src/data/public-suffix-list.txt, written by scripts/update-psl.mjs), a
// text file the panel reads from its own origin once, as the bar first shows. Until then, and where
// it can't be read, the whole host counts as the registrable domain, so nothing is cut. An IDN stays
// in the punycode the browser gives ("xn--…"), so no homograph renders.

import listUrl from '../data/public-suffix-list.txt?url'

/** The list's rules: plain ones, wildcards ("*.ck" kept as "ck") and exceptions ("!www.ck" as "www.ck"). */
export interface Suffixes {
  rules: Set<string>
  wild: Set<string>
  except: Set<string>
}

/** The rules of the list's text, one per line; "//" lines are its notice. */
export function suffixesOf(text: string): Suffixes {
  const s: Suffixes = { rules: new Set(), wild: new Set(), except: new Set() }
  for (const line of text.split('\n')) {
    const r = line.trim()
    if (!r || r.startsWith('//')) continue
    if (r.startsWith('!')) s.except.add(r.slice(1))
    else if (r.startsWith('*.')) s.wild.add(r.slice(2))
    else s.rules.add(r)
  }
  return s
}

/** How many labels of `labels` are the public suffix: an exception rule's minus its first label,
 * else the longest rule that matches, else one (the list's default rule, "*"). */
function suffixLabels(labels: string[], s: Suffixes): number {
  let best = 1
  for (let i = 0; i < labels.length; i++) {
    const name = labels.slice(i).join('.')
    if (s.except.has(name)) return labels.length - i - 1
    const n = labels.length - i
    if (n > best && (s.rules.has(name) || (i + 1 < labels.length && s.wild.has(labels.slice(i + 1).join('.'))))) best = n
  }
  return best
}

/** A host in two parts: the subdomains with their last dot ("app."), none where there are none, and
 * the registrable domain with the port where the origin has one ("example.org", "localhost:5173"). */
export interface HostParts {
  sub: string
  domain: string
}

/** The parts of `origin`'s host by the list `s`. The whole host is the domain where nothing may be
 * cut: no list (not read yet), an IP address, a name of one label, a public suffix itself. */
export function hostParts(origin: string, s: Suffixes | null): HostParts {
  let url: URL
  try {
    url = new URL(origin)
  } catch {
    return { sub: '', domain: origin }
  }
  const host = url.hostname
  const port = url.port ? `:${url.port}` : ''
  const labels = host.split('.')
  if (!s || !host || host.startsWith('[') || /^[\d.]+$/.test(host) || labels.length < 2 || labels.some((l) => !l)) return { sub: '', domain: host + port }
  const keep = suffixLabels(labels, s) + 1
  if (keep >= labels.length) return { sub: '', domain: host + port }
  return { sub: `${labels.slice(0, labels.length - keep).join('.')}.`, domain: labels.slice(-keep).join('.') + port }
}

/** How many characters of the subdomains `sub` the bar cuts from their start, where the whole host
 * takes more than two lines (#181): whole labels, as few as let `fits` say the host, "…" and the
 * labels left before the registrable domain, takes two lines at most; all of them where even "…"
 * and the registrable domain alone don't, as the registrable domain is never cut. None where the
 * host fits. */
export function cutSub(sub: string, fits: (shown: string) => boolean): number {
  if (!sub || fits(sub)) return 0
  // after each of the subdomains' dots: the last is their end, all of them cut
  const ends = [...sub.matchAll(/\./g)].map((m) => m.index + 1)
  let lo = 0
  let hi = ends.length - 1
  while (lo < hi) {
    const mid = (lo + hi) >> 1
    if (fits(`…${sub.slice(ends[mid])}`)) hi = mid
    else lo = mid + 1
  }
  return ends[lo]
}

/** The letter of the site's letter disc: the registrable domain's first letter or digit. */
export const letterOf = (parts: HostParts): string => /[a-z0-9]/i.exec(parts.domain)?.[0].toUpperCase() ?? '·'

let loaded: Suffixes | null = null
let loading: Promise<Suffixes> | null = null

/** The list, once read; null before. */
export const suffixesNow = (): Suffixes | null => loaded

/** Reads the list from the app's own file once per page; again on the next call if reading failed. */
export function loadSuffixes(): Promise<Suffixes> {
  return (loading ??= fetch(listUrl)
    .then((r) => {
      if (!r.ok) throw new Error(`${listUrl}: ${r.status}`)
      return r.text()
    })
    .then((t) => (loaded = suffixesOf(t)))
    .catch((e) => {
      loading = null
      throw e
    }))
}
