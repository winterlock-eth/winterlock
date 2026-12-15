// Updates the Public Suffix List that comes with the app (src/lib/site-name.ts): the site bar keeps a
// host's registrable domain whole by it (screens/site-bar.tsx). The list is the one browsers use,
// https://github.com/publicsuffix/list, under the Mozilla Public License 2.0.
//
//   node scripts/update-psl.mjs <commit>               download, check, write
//   node scripts/update-psl.mjs <commit> --from <file> check and write a public_suffix_list.dat
//                                                      downloaded before
//
// <commit> is a commit of the list's main branch, 40 hex digits; the latest is
//   git ls-remote https://github.com/publicsuffix/list refs/heads/main
// Downloaded: public_suffix_list.dat at <commit>, from raw.githubusercontent.com, nothing else, and
// nothing in it is run. Refused, with nothing written: a file without the list's ICANN and private
// sections, or with fewer than 5,000 rules. Each rule is its line's first word, an IDN in punycode
// (as a browser gives a host); a rule that isn't labels of letters, digits and hyphens, with "*."
// or "!" before them where the list has them, is dropped and counted.
//
// Written (--out <dir>, by default this app's folder; the build reads only these, offline):
//   src/data/public-suffix-list.txt              the rules, one per line, in byte order, each once,
//                                                after the list's licence notice
//   public/third-party/public-suffix-list.txt    where the list comes from, its commit and licence,
//                                                which the app ships

import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { domainToASCII, fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const REPO = 'publicsuffix/list'
const SOURCE = `https://github.com/${REPO}`
const MAX_BYTES = 4 << 20
const MIN_RULES = 5000
const LABEL = '[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?'
const RULE = new RegExp(`^(?:!|\\*\\.)?${LABEL}(?:\\.${LABEL})*$`)
const NOTICE =
  '// This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of the MPL was not distributed with this file, You can obtain one at https://mozilla.org/MPL/2.0/.'

class Refused extends Error {}
const refuse = (why) => {
  throw new Refused(why)
}

/** A rule in punycode, or null where it isn't one: the list writes an IDN in Unicode. */
function ascii(rule) {
  const lead = rule.startsWith('!') ? '!' : rule.startsWith('*.') ? '*.' : ''
  const name = domainToASCII(rule.slice(lead.length))
  const out = name && `${lead}${name}`
  return out && RULE.test(out) ? out : null
}

/** The rules of the list's text, checked; refuses where it isn't the list. */
export function rules(text) {
  if (!text.includes('===BEGIN ICANN DOMAINS===') || !text.includes('===BEGIN PRIVATE DOMAINS===')) refuse('not the Public Suffix List: its ICANN and private sections are missing')
  const kept = new Set()
  let dropped = 0
  for (const line of text.split('\n')) {
    const rule = line.trim().split(/\s/)[0]
    if (!rule || rule.startsWith('//')) continue
    const r = ascii(rule.toLowerCase())
    if (r) kept.add(r)
    else dropped++
  }
  if (kept.size < MIN_RULES) refuse(`${kept.size} rules, fewer than ${MIN_RULES}`)
  return { rules: [...kept].sort(), dropped }
}

/** What to write for `commit`, from the list's text. */
export function build(commit, text) {
  const { rules: list, dropped } = rules(text)
  const at = `${SOURCE}/blob/${commit}/public_suffix_list.dat`
  return {
    dropped,
    count: list.length,
    data: [NOTICE, `// The Public Suffix List's rules, from ${at}: each rule once, an IDN in punycode, in byte order.`, ...list, ''].join('\n'),
    notice: [
      'A copy of the Public Suffix List\'s rules comes with Winterlock (app/src/data/public-suffix-list.txt):',
      'the site bar keeps a host\'s registrable domain whole by it.',
      `Source: ${SOURCE}`,
      `Commit: ${commit}`,
      `Its Source Code Form: ${at}`,
      'Licence: the Mozilla Public License, v. 2.0, https://mozilla.org/MPL/2.0/',
      '',
    ].join('\n'),
  }
}

async function download(commit) {
  const url = `https://raw.githubusercontent.com/${REPO}/${commit}/public_suffix_list.dat`
  const r = await fetch(url, { redirect: 'error' })
  if (!r.ok) refuse(`${url}: HTTP ${r.status}`)
  const bytes = Buffer.from(await r.arrayBuffer())
  if (bytes.length > MAX_BYTES) refuse(`${url}: larger than ${MAX_BYTES} bytes`)
  console.log(`downloaded ${url}`)
  return bytes
}

async function main(argv) {
  const [commit, ...rest] = argv
  if (!/^[0-9a-f]{40}$/.test(commit ?? '')) refuse('usage: node scripts/update-psl.mjs <commit, 40 hex digits> [--from <file>] [--out <dir>]')
  const opts = { from: null, out: join(here, '..') }
  for (let i = 0; i < rest.length; i += 2) {
    const k = rest[i].replace(/^--/, '')
    if (!['from', 'out'].includes(k) || rest[i + 1] === undefined) refuse(`unknown option ${rest[i]}`)
    opts[k] = rest[i + 1]
  }
  const bytes = opts.from ? readFileSync(opts.from) : await download(commit)
  if (bytes.length > MAX_BYTES) refuse(`larger than ${MAX_BYTES} bytes`)
  const out = build(commit, new TextDecoder('utf-8', { fatal: true }).decode(bytes))
  mkdirSync(join(opts.out, 'src/data'), { recursive: true })
  mkdirSync(join(opts.out, 'public/third-party'), { recursive: true })
  writeFileSync(join(opts.out, 'src/data/public-suffix-list.txt'), out.data)
  writeFileSync(join(opts.out, 'public/third-party/public-suffix-list.txt'), out.notice)
  console.log(`${out.count} rules kept, ${out.dropped} dropped`)
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2)).catch((e) => {
    console.error(e instanceof Refused ? `refused: ${e.message}` : e)
    process.exit(1)
  })
}
