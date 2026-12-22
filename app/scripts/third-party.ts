// Puts the licences of the third-party files a build bundles into the package's third-party/ folder,
// beside PhishDestroy's (which public/third-party/ puts there). It runs in vite build, so the
// extension's package (scripts/build-extension.mjs) and its zips carry them too:
//   fonts/OFL-*.txt       the SIL Open Font License of each bundled font
//   token-logos/NOTICE    the token logos' sources, licences and trademark note
//   network-logos/NOTICE  the network logos' source, licence and trademark note
//   npm-packages.md       the npm packages in the scripts, each with its licence and notice files;
//                         for a package that has none, its notice from app/third-party/
//   rust-crates.md        the Rust crates in the WebAssembly modules it bundles, each with its
//                         licence, from app/third-party/rust-crates.json (scripts/rust-crates.ts)
//   README.txt            each third-party file in the package and its licence, and each
//                         WebAssembly module's Rust crates
// A font or a logo without a licence here, an npm package with neither a licence file nor a notice
// here, or a WebAssembly module or a crate not in rust-crates.json, fails the build. The workers
// under src/core/ bundle no npm package.
import { readFileSync, readdirSync } from 'node:fs'
import { basename, dirname, join, relative, resolve, sep } from 'node:path'
import { fileURLToPath } from 'node:url'
import type { Plugin, Rollup } from 'vite'
import { WASM, byName, readList, type CrateList } from './rust-crates'

/** The repository's root: the paths below are relative to it. */
const ROOT = fileURLToPath(new URL('../..', import.meta.url))

/** Each third-party file, or folder (ending in /) of them, the app may bundle, and its licence. */
export const LICENCES: Record<string, string> = {
  'fonts/alpenglow-mask.woff2': 'fonts/OFL-dm-mono.txt', // DM Mono's "#" alone: a Modified Version of DM Mono
  'fonts/atkinson-mono.woff2': 'fonts/OFL-atkinson-mono.txt',
  'fonts/atkinson-next.woff2': 'fonts/OFL-atkinson-next.txt',
  'fonts/atkinson-next-approx.woff2': 'fonts/OFL-atkinson-next.txt', // its "≈" alone
  'fonts/bricolage-grotesque.woff2': 'fonts/OFL-bricolage-grotesque.txt',
  'fonts/dm-mono-400.woff2': 'fonts/OFL-dm-mono.txt',
  'fonts/dm-mono-500.woff2': 'fonts/OFL-dm-mono.txt',
  'design/token-logos/': 'design/token-logos/NOTICE',
  'design/network-logos/': 'design/network-logos/NOTICE',
  'design/browser-logos/': 'design/browser-logos/NOTICE',
  'app/src/data/phishdestroy.txt': 'app/public/third-party/phishdestroy-destroylist.txt',
  'app/src/data/public-suffix-list.txt': 'app/public/third-party/public-suffix-list.txt',
}
/** Folders of third-party files: a file bundled from one must have its licence in LICENCES. */
export const THIRD_PARTY = ['fonts/', 'design/token-logos/', 'design/network-logos/', 'design/browser-logos/']
/** npm packages, by name@version, that ship no licence file, and the notice that stands for it. */
export const NPM_NOTICES: Record<string, string> = {
  'qrcode-generator@2.0.4': 'app/third-party/qrcode-generator-2.0.4.txt',
  'uint8arrays@3.1.1': 'app/third-party/uint8arrays-3.1.1.txt',
}
/** Lines an npm package's licence asks the package's notices to carry, by its name or scope (ending in /). */
export const NPM_CREDITS: Record<string, string> = {
  '@reown/': 'Portions © 2025 Reown, Inc. All Rights Reserved', // the WalletConnect Community License, 2(a)
  '@walletconnect/': 'Portions © 2025 Reown, Inc. All Rights Reserved',
}

/** The licence of the file at `path` in the repository, none for the app's own; throws for a third-party file without one. */
export function licenceOf(path: string): string | undefined {
  const licence = LICENCES[path] ?? Object.entries(LICENCES).find(([k]) => k.endsWith('/') && path.startsWith(k))?.[1]
  if (!licence && THIRD_PARTY.some((d) => path.startsWith(d))) throw new Error(`${path} is bundled without its licence: add it to LICENCES in app/scripts/third-party.ts`)
  return licence
}

/** Where a licence is in the package: where public/ puts it, else third-party/<its folder>/<its name>. */
export function shippedAs(licence: string): string {
  return licence.startsWith('app/public/') ? licence.slice('app/public/'.length) : `third-party/${basename(dirname(licence))}/${basename(licence)}`
}

/** The folder of the npm package a bundled module is from: the one after its last node_modules/. */
function packageDir(id: string): string | undefined {
  const at = id.lastIndexOf('/node_modules/')
  if (at < 0 || id.startsWith('\0')) return
  const start = at + '/node_modules/'.length
  const [first, second] = id.slice(start).split('/')
  return id.slice(0, start) + (first.startsWith('@') ? `${first}/${second}` : first)
}

/** The npm packages in the bundle's scripts, each with its licence and notice files, or its notice in NPM_NOTICES; first the lines NPM_CREDITS gives. */
export function npmPackages(bundle: Rollup.OutputBundle): string {
  const dirs = new Set<string>()
  for (const f of Object.values(bundle)) {
    if (f.type !== 'chunk') continue
    for (const id of f.moduleIds) {
      const dir = packageDir(id.split(sep).join('/'))
      if (dir) dirs.add(dir)
    }
  }
  const entries = new Map<string, string>()
  const credits = new Set<string>()
  for (const dir of dirs) {
    const { name, version, license } = JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8'))
    for (const [k, line] of Object.entries(NPM_CREDITS)) if (name === k || (k.endsWith('/') && name.startsWith(k))) credits.add(line)
    const key = `${name}@${version}`
    const files = readdirSync(dir).filter((f) => /^(licen[cs]e|copying|notice)/i.test(f)).sort().map((f) => join(dir, f))
    if (!files.length && NPM_NOTICES[key]) files.push(resolve(ROOT, NPM_NOTICES[key]))
    if (!files.length) throw new Error(`${key} is bundled without its licence: its package has no licence file, so add a notice to NPM_NOTICES in app/scripts/third-party.ts`)
    entries.set(key, `## ${name} ${version}${license ? ` (${license})` : ''}\n\n${files.map((f) => readFileSync(f, 'utf8').trim()).join('\n\n')}\n`)
  }
  return ['# The npm packages in assets/*.js, each with its licence\n', ...[...credits].map((c) => `${c}\n`), ...[...entries.values()].sort()].join('\n')
}

/** A bundled WebAssembly module's name as scripts/build-wasm.sh writes it: from its source, or from its file's name without the hash for one a worker bundles (which keeps no source). */
const wasmName = (f: Rollup.OutputAsset) => basename(f.originalFileNames[0] ?? f.fileName.replace(/-[\w-]{8}\.wasm$/, '.wasm'))

/** The Rust crates in the bundle's WebAssembly modules, each with its licence, from the list; and the index's lines for each module, naming its crates. Throws for a module or a crate not in the list. */
export function rustCrates(bundle: Rollup.OutputBundle, list: CrateList = readList()): { lines: string[]; text?: string } {
  const lines: string[] = []
  const keys = new Set<string>()
  const crate = (k: string) => {
    const c = list.crates[k]
    if (!c || !Object.keys(c.files).length) throw new Error(`${k} is compiled in without its licence: run node scripts/rust-crates.ts in app/`)
    return `${k.replace('@', ' ')}${c.license ? ` (${c.license})` : ''}`
  }
  for (const f of Object.values(bundle)) {
    if (f.type !== 'asset' || !f.fileName.endsWith('.wasm')) continue
    const wasm = wasmName(f)
    const crates = list.modules[wasm]
    if (!crates || !WASM[wasm]) throw new Error(`${f.fileName} is bundled without its Rust crates' licences: add ${wasm} to WASM in app/scripts/rust-crates.ts and run it`)
    for (const k of crates) keys.add(k)
    lines.push([`${f.fileName} (app/src/wasm/${wasm}, built from ${WASM[wasm].from}): its Rust crates, each with its licence in third-party/rust-crates.md`, ...crates.map((k) => `  ${crate(k)}`)].join('\n'))
  }
  if (!keys.size) return { lines }
  const sections = [...keys].sort(byName).map((k) => `## ${crate(k)}\n\n${Object.values(list.crates[k].files).map((t) => t.trim()).join('\n\n')}\n`)
  return { lines, text: ['# The Rust crates in assets/*.wasm, each with its licence\n', ...sections].join('\n') }
}

/** The plugin: the licences of the bundle's third-party files, its npm packages' list, its Rust crates' list, and the index. */
export function thirdPartyLicences(): Plugin {
  let root = ''
  return {
    name: 'winterlock-third-party',
    apply: 'build',
    configResolved(c) {
      root = c.root
    },
    generateBundle(_, bundle) {
      const lines: string[] = []
      const licences = new Set<string>()
      for (const f of Object.values(bundle)) {
        if (f.type !== 'asset') continue
        for (const name of f.originalFileNames) {
          const path = relative(ROOT, resolve(root, name)).split(sep).join('/')
          const licence = licenceOf(path)
          if (!licence) continue
          licences.add(licence)
          lines.push(`${f.fileName} (${path}): ${shippedAs(licence)}`)
        }
      }
      const packages = npmPackages(bundle)
      const rust = rustCrates(bundle)
      lines.push(...rust.lines)
      for (const l of [...licences].sort()) {
        if (!l.startsWith('app/public/')) this.emitFile({ type: 'asset', fileName: shippedAs(l), source: readFileSync(resolve(ROOT, l)) })
      }
      this.emitFile({ type: 'asset', fileName: 'third-party/npm-packages.md', source: packages })
      if (rust.text) this.emitFile({ type: 'asset', fileName: 'third-party/rust-crates.md', source: rust.text })
      const index = ['The third-party files in this package, each with its licence:', '', ...lines.sort(), 'assets/*.js: the npm packages in third-party/npm-packages.md, each with its licence', '']
      this.emitFile({ type: 'asset', fileName: 'third-party/README.txt', source: index.join('\n') })
    },
  }
}
