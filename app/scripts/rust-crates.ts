// The Rust crates compiled into each WebAssembly module scripts/build-wasm.sh builds, each with its
// licence texts, in app/third-party/rust-crates.json: committed, and the build's third-party/ folder
// takes the crates of the modules it bundles from it (scripts/third-party.ts). The crates are
// cargo's, offline, from Cargo.lock: `cargo tree` on each module's crate, with the default features
// build-wasm.sh builds it with, for wasm32-unknown-unknown, without build dependencies and
// procedural macros (they run where the module is built and aren't in it). The workspace's own
// crates are Winterlock's, under its licence, and aren't listed. The texts are each crate's licence
// files as cargo unpacked it (~/.cargo/registry/src/); for a crate without any, its notice from
// app/third-party/. A crate with neither fails.
//
//   node scripts/rust-crates.ts           writes app/third-party/rust-crates.json
//   node scripts/rust-crates.ts --check   fails if the file isn't what it would write (build-wasm.sh)
import { execFileSync } from 'node:child_process'
import { existsSync, readFileSync, readdirSync, statSync, writeFileSync } from 'node:fs'
import { homedir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'

/** The repository's root: the paths below are relative to it. */
const ROOT = fileURLToPath(new URL('../..', import.meta.url))
export const LIST = 'app/third-party/rust-crates.json'

/** Each module build-wasm.sh builds, by its file's name: the crate it's built from and that crate's folder. */
export const WASM: Record<string, { crate: string; from: string }> = {
  'core_bg.wasm': { crate: 'winterlock-core-wasm', from: 'core-wasm/' },
  'board_bg.wasm': { crate: 'winterlock-board-wasm', from: 'hardware/board-signer/wasm/' },
  'admin_bg.wasm': { crate: 'winterlock-admin-tool', from: 'android/testtool/' },
}
/** Crates, by name@version, that ship no licence file, and the notice that stands for it. */
export const RUST_NOTICES: Record<string, string> = {
  'bitcoin-consensus-encoding@1.3.0': 'app/third-party/rust-bitcoin.txt',
  'bitcoin-internals@0.6.0': 'app/third-party/rust-bitcoin.txt',
  'bitcoin-internals@0.7.0': 'app/third-party/rust-bitcoin.txt',
  'bitcoin_hashes@1.2.0': 'app/third-party/rust-bitcoin.txt',
  'embedded-graphics-core@0.4.1': 'app/third-party/embedded-graphics-core-0.4.1.txt',
  'embedded-storage@0.3.2': 'app/third-party/embedded-storage-0.3.2.txt',
}

/** Order by name, then version: name@version as "name version". */
export const byName = (a: string, b: string) => (a.replace('@', ' ') < b.replace('@', ' ') ? -1 : 1)

/** A crate's licence field and its licence texts, by file. */
export type Crate = { license: string; files: Record<string, string> }
/** Each module's crates, by name@version, and each crate's licence. */
export type CrateList = { modules: Record<string, string[]>; crates: Record<string, Crate> }

/** The crates cargo compiles into the module built from `crate`, by name@version, with their licence fields. */
function compiled(crate: string): Map<string, string> {
  const args = ['tree', '--frozen', '-p', crate, '--target', 'wasm32-unknown-unknown', '-e', 'normal,no-proc-macro', '--prefix', 'none', '--format', '{p}\t{l}']
  const crates = new Map<string, string>()
  for (const line of execFileSync('cargo', args, { cwd: ROOT, encoding: 'utf8' }).split('\n')) {
    if (!line) continue
    const [p, license] = line.replace(/ \(\*\)$/, '').split('\t')
    const [, name, version, source] = /^(\S+) v(\S+)(?: \((.+)\))?$/.exec(p) ?? []
    if (!name) throw new Error(`cargo tree gave "${line}"`)
    if (source?.startsWith(ROOT)) continue
    if (source) throw new Error(`${name}@${version} is from ${source}: only crates.io's crates and the workspace's own are read`)
    crates.set(`${name}@${version}`, license.trim())
  }
  return crates
}

/** A crates.io crate's folder, where cargo unpacked it to build. */
function sourceOf(key: string): string {
  const [name, version] = key.split('@')
  const src = join(process.env.CARGO_HOME ?? join(homedir(), '.cargo'), 'registry', 'src')
  const dir = (existsSync(src) ? readdirSync(src) : []).map((index) => join(src, index, `${name}-${version}`)).find((d) => existsSync(d))
  if (!dir) throw new Error(`${key} isn't in ${src}: build the WebAssembly first (npm run wasm)`)
  return dir
}

/** A crate's licence files in its folder `dir` (a folder of them by its files), or its notice in RUST_NOTICES; throws for a crate with neither. */
export function licenceFiles(key: string, dir: string, wasm: string): Record<string, string> {
  const files: Record<string, string> = {}
  for (const f of readdirSync(dir).filter((f) => /^(un)?licen[cs]e|^(copying|copyright|notice)/i.test(f)).sort()) {
    const path = join(dir, f)
    if (statSync(path).isDirectory()) for (const g of readdirSync(path).sort()) files[`${f}/${g}`] = readFileSync(join(path, g), 'utf8')
    else files[f] = readFileSync(path, 'utf8')
  }
  if (!Object.keys(files).length && RUST_NOTICES[key]) files[RUST_NOTICES[key]] = readFileSync(join(ROOT, RUST_NOTICES[key]), 'utf8')
  if (!Object.keys(files).length) throw new Error(`${key} is compiled into ${wasm} without its licence: its crate has no licence file, so add a notice to RUST_NOTICES in app/scripts/rust-crates.ts`)
  return files
}

/** The list as cargo compiles the modules now. */
export function crateList(): CrateList {
  const list: CrateList = { modules: {}, crates: {} }
  for (const [wasm, { crate }] of Object.entries(WASM)) {
    const crates = compiled(crate)
    list.modules[wasm] = [...crates.keys()].sort(byName)
    for (const [key, license] of crates) list.crates[key] ??= { license, files: licenceFiles(key, sourceOf(key), wasm) }
  }
  list.crates = Object.fromEntries(Object.entries(list.crates).sort(([a], [b]) => byName(a, b)))
  return list
}

/** The committed list. */
export const readList = (): CrateList => JSON.parse(readFileSync(join(ROOT, LIST), 'utf8'))

/** How the committed list differs from the crates compiled now: the crates a module gains or loses, and those whose licence changed. */
export function differences(committed: CrateList, now: CrateList): string[] {
  const out: string[] = []
  for (const wasm of new Set([...Object.keys(committed.modules), ...Object.keys(now.modules)])) {
    const was = committed.modules[wasm] ?? []
    const is = now.modules[wasm] ?? []
    const added = is.filter((k) => !was.includes(k))
    const dropped = was.filter((k) => !is.includes(k))
    if (added.length) out.push(`${wasm} compiles in ${added.join(', ')}, not in the list`)
    if (dropped.length) out.push(`${wasm} no longer compiles in ${dropped.join(', ')}`)
  }
  for (const key of Object.keys(now.crates)) {
    if (committed.crates[key] && JSON.stringify(committed.crates[key]) !== JSON.stringify(now.crates[key])) out.push(`${key}'s licence changed`)
  }
  return out
}

const text = (list: CrateList) => `${JSON.stringify(list, null, 2)}\n`

if (import.meta.main) {
  try {
    const now = crateList()
    if (process.argv[2] !== '--check') writeFileSync(join(ROOT, LIST), text(now))
    else if (text(now) !== readFileSync(join(ROOT, LIST), 'utf8')) {
      const why = differences(readList(), now)
      throw new Error(`${LIST} isn't the Rust crates compiled into the WebAssembly (${why.join('; ') || 'not as written'}): run node scripts/rust-crates.ts in app/ and commit it`)
    }
  } catch (e) {
    console.error((e as Error).message)
    process.exit(1)
  }
}
