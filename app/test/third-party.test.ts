// The licences a build puts beside the third-party files it bundles (scripts/third-party.ts): every
// font and logo in the repository's folders of third-party files has one; the fonts the design
// copy's CSS loads and the logos the app imports, bundled, take theirs into third-party/ with the
// index naming each; the npm packages in the scripts get their licence files or the notice kept
// here; the WebAssembly modules' Rust crates get theirs from the committed list, which is the
// crates cargo compiles into each module (scripts/rust-crates.ts; cargo tree, offline); and a
// font, a logo, an npm package or a crate without a licence fails the build. The plugin runs on
// stand-in bundles: no vite build.

import { mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { describe, expect, it } from 'vitest'
import { RUST_NOTICES, WASM, byName, crateList, differences, licenceFiles, readList, type CrateList } from '../scripts/rust-crates'
import { LICENCES, NPM_NOTICES, THIRD_PARTY, licenceOf, rustCrates, shippedAs, thirdPartyLicences } from '../scripts/third-party'

const ROOT = fileURLToPath(new URL('../..', import.meta.url))
const APP = join(ROOT, 'app')
const read = (path: string) => readFileSync(join(ROOT, path), 'utf8')

/** The fonts the design copy's CSS loads, by their paths in the repository. */
const cssFonts = () =>
  ['tokens.css', 'base.css', 'components.css'].flatMap((f) => [...read(`design/${f}`).matchAll(/url\('\.\.\/(fonts\/[\w-]+\.woff2)'\)/g)].map((m) => m[1]))
/** The design copy's logos the app's code imports, by their paths in the repository: each a module
 * imports, and every SVG in a folder a module globs (lib/token-logos.ts). */
function importedLogos(dir = join(APP, 'src')): string[] {
  return readdirSync(dir, { withFileTypes: true }).flatMap((e) => {
    if (e.isDirectory()) return importedLogos(join(dir, e.name))
    if (!/\.tsx?$/.test(e.name)) return []
    const code = readFileSync(join(dir, e.name), 'utf8')
    const globbed = [...code.matchAll(/import\.meta\.glob(?:<\w+>)?\('(?:\.\.\/)+(design\/[\w-]+-logos\/)\*\.svg'/g)].map((m) => m[1])
    return [
      ...[...code.matchAll(/from '(?:\.\.\/)+(design\/[\w-]+-logos\/[^']+)'/g)].map((m) => m[1]),
      ...globbed.flatMap((d) => readdirSync(join(ROOT, d)).filter((f) => f.endsWith('.svg')).map((f) => d + f)),
    ]
  })
}

type Emitted = { fileName: string; source: string | Uint8Array }
/** The plugin run on a stand-in bundle: assets from these paths in the repository, a script of these modules, and these WebAssembly assets. */
function build(assets: string[], modules: string[] = [], wasm: Record<string, unknown>[] = []) {
  const plugin = thirdPartyLicences()
  ;(plugin.configResolved as (c: { root: string }) => void)({ root: APP })
  const bundle: Record<string, unknown> = Object.fromEntries(
    assets.map((p, i) => [`assets/${i}`, { type: 'asset', fileName: `assets/${p.split('/').pop()!.replace('.', `-h${i}.`)}`, originalFileNames: [`../${p}`] }]),
  )
  for (const w of wasm) bundle[w.fileName as string] = w
  bundle['assets/index.js'] = { type: 'chunk', fileName: 'assets/index.js', moduleIds: modules }
  const emitted: Emitted[] = []
  ;(plugin.generateBundle as (this: unknown, o: unknown, b: unknown) => void).call({ emitFile: (f: Emitted) => emitted.push(f) }, {}, bundle)
  const text = (name: string) => String(emitted.find((f) => f.fileName === name)?.source ?? '')
  return { files: emitted.map((f) => f.fileName).sort(), emitted, text, bundle }
}

describe('the third-party files in the repository', () => {
  it('every font, token logo, network logo and browser logo has its licence, a file that exists', () => {
    for (const dir of THIRD_PARTY) {
      const files = readdirSync(join(ROOT, dir)).filter((f) => !/^(OFL-.*\.txt|NOTICE)$/.test(f))
      expect(files.length, dir).toBeGreaterThan(0)
      for (const f of files) {
        const licence = licenceOf(`${dir}${f}`)
        expect(licence, `${dir}${f}`).toBeDefined()
        expect(read(licence!).length, licence).toBeGreaterThan(500)
      }
    }
  })

  it('each font under the SIL Open Font License of its family; the mask under DM Mono’s, whose “#” it is', () => {
    const fonts = Object.keys(LICENCES).filter((k) => k.startsWith('fonts/'))
    expect(fonts.sort()).toEqual(readdirSync(join(ROOT, 'fonts')).filter((f) => f.endsWith('.woff2')).map((f) => `fonts/${f}`).sort())
    for (const f of fonts) expect(read(LICENCES[f])).toContain('SIL Open Font License, Version 1.1')
    expect(read(LICENCES['fonts/alpenglow-mask.woff2'])).toContain('The DM Mono Project Authors')
    expect(read(LICENCES['fonts/bricolage-grotesque.woff2'])).toContain('The Bricolage Grotesque Project Authors')
    expect(read(LICENCES['design/token-logos/'])).toContain('web3icons, its LICENCE file')
    expect(read(LICENCES['design/network-logos/'])).toContain('web3icons, its LICENCE file')
  })

  it('the app’s own files need none', () => {
    for (const p of ['design/icons.svg', 'design/grain.svg', 'app/src/wasm/core_bg.wasm', 'app/public/icons/icon.svg']) expect(licenceOf(p)).toBeUndefined()
  })
})

describe('a build', () => {
  it('puts the licence of each font and logo it bundles in third-party/, and names each in the index', () => {
    const fonts = cssFonts()
    const logos = [...new Set(importedLogos())]
    expect(fonts).toContain('fonts/bricolage-grotesque.woff2')
    expect(fonts).toContain('fonts/alpenglow-mask.woff2')
    expect(logos).toContain('design/token-logos/1-native.svg')
    // every token logo, by the token logos' glob: USDT, DAI and WBTC on each chain among them
    for (const f of readdirSync(join(ROOT, 'design/token-logos')).filter((f) => f.endsWith('.svg'))) expect(logos).toContain(`design/token-logos/${f}`)
    expect(logos).toContain('design/token-logos/42161-0x2f2a2543b76a4166549f7aab2e75bef0aefc5b0f.svg')
    // the networks' logos, by the site bar's glob (lib/site-chains.ts)
    expect(logos).toEqual(expect.arrayContaining(['1', '10', '42161', '8453'].map((c) => `design/network-logos/${c}.svg`)))
    const b = build([...fonts, ...logos, 'design/icons.svg', 'app/src/data/phishdestroy.txt'])
    const index = b.text('third-party/README.txt')
    for (const p of [...fonts, ...logos]) {
      const licence = licenceOf(p)!
      expect(b.text(shippedAs(licence)), p).toBe(read(licence))
      const asset = Object.values(b.bundle).find((f: any) => f.originalFileNames?.[0] === `../${p}`) as { fileName: string }
      expect(index).toContain(`${asset.fileName} (${p}): ${shippedAs(licence)}\n`)
    }
    expect(b.files).toContain('third-party/fonts/OFL-dm-mono.txt')
    expect(b.files).toContain('third-party/token-logos/NOTICE')
    expect(b.files).toContain('third-party/network-logos/NOTICE')
    // PhishDestroy's notice is public/'s, copied as it is: named, not written again
    expect(index).toMatch(/assets\/phishdestroy-h\d+\.txt \(app\/src\/data\/phishdestroy\.txt\): third-party\/phishdestroy-destroylist\.txt\n/)
    expect(b.files).not.toContain('third-party/phishdestroy-destroylist.txt')
    expect(index).not.toContain('icons')
    // each licence once, however many fonts share it
    expect(b.files.filter((f) => f === 'third-party/fonts/OFL-dm-mono.txt')).toHaveLength(1)
  })

  it('lists the npm packages in its scripts with their licences, and the notice for one that has no licence file', () => {
    const nm = join(APP, 'node_modules')
    const b = build([], [join(nm, 'preact/dist/preact.module.js'), join(nm, 'preact/hooks/dist/hooks.module.js'), join(nm, 'qrcode-generator/dist/qrcode.mjs'), join(APP, 'src/ui.tsx'), '\0vite/preload-helper.js'])
    const list = b.text('third-party/npm-packages.md')
    const preact = JSON.parse(readFileSync(join(nm, 'preact/package.json'), 'utf8')).version
    expect(list.match(/^## .*$/gm)).toEqual([`## preact ${preact} (MIT)`, '## qrcode-generator 2.0.4 (MIT)'])
    expect(list).toContain(readFileSync(join(nm, 'preact/LICENSE'), 'utf8').trim())
    expect(list).toContain(read(NPM_NOTICES['qrcode-generator@2.0.4']).trim())
    expect(list).toContain('Copyright (c) 2009 Kazuhiko Arase')
    expect(list).not.toContain('Reown')
    expect(b.text('third-party/README.txt')).toContain('assets/*.js: the npm packages in third-party/npm-packages.md')
  })

  it('carries the line WalletConnect’s licence asks for, once, when it bundles WalletConnect', () => {
    const nm = join(APP, 'node_modules')
    const list = build([], [join(nm, '@walletconnect/core/dist/index.es.js'), join(nm, '@reown/walletkit/dist/index.es.js')]).text('third-party/npm-packages.md')
    expect(list.startsWith('# The npm packages in assets/*.js, each with its licence\n\nPortions © 2025 Reown, Inc. All Rights Reserved\n\n## ')).toBe(true)
    expect(list.match(/^Portions ©.*$/gm)).toHaveLength(1)
    expect(list).toContain('WALLETCONNECT COMMUNITY LICENSE AGREEMENT')
  })

  it('fails for a font bundled without its licence; a new logo takes its folder’s NOTICE', () => {
    expect(() => build(['fonts/new-face.woff2'])).toThrow('fonts/new-face.woff2 is bundled without its licence')
    expect(() => build(['design/browser-logos/edge.svg'])).not.toThrow()
    expect(() => build(['design/visuals/x.svg'])).not.toThrow()
  })

  it('fails for an npm package with neither a licence file nor a notice here', () => {
    const dir = join(mkdtempSync(join(tmpdir(), 'third-party-')), 'node_modules', 'no-licence')
    mkdirSync(join(dir, 'dist'), { recursive: true })
    writeFileSync(join(dir, 'package.json'), JSON.stringify({ name: 'no-licence', version: '1.0.0', license: 'MIT' }))
    expect(() => build([], [join(dir, 'dist/index.js')])).toThrow('no-licence@1.0.0 is bundled without its licence')
    // a notice is for one version: another version of qrcode-generator without a licence file fails too
    const qr = join(dir, '..', 'qrcode-generator')
    mkdirSync(qr)
    writeFileSync(join(qr, 'package.json'), JSON.stringify({ name: 'qrcode-generator', version: '9.9.9', license: 'MIT' }))
    expect(() => build([], [join(qr, 'qrcode.mjs')])).toThrow('qrcode-generator@9.9.9 is bundled without its licence')
  })
})

/** A WebAssembly asset as vite bundles it: the admin module from its source, the workers' (core, board) without one. */
const wasmAsset = (name: string, hash: string, source?: string) => ({ type: 'asset', fileName: `assets/${name}-${hash}.wasm`, originalFileNames: source ? [source] : [] })
const CORE = wasmAsset('core_bg', 'BPMrWT7t')
const ADMIN = wasmAsset('admin_bg', 'BWZPArUZ', 'src/wasm/admin_bg.wasm')
const BOARD = wasmAsset('board_bg', 'B6AXi2Em')

describe('the Rust crates in the WebAssembly', () => {
  const list = readList()

  it('the committed list is the crates cargo compiles into each module, each with its licence texts', () => {
    const now = crateList()
    expect(differences(list, now)).toEqual([])
    expect(now).toEqual(list)
  })

  it('lists every module build-wasm.sh builds, and carries the licences the crates name', () => {
    const built = [...read('app/scripts/build-wasm.sh').matchAll(/--out-name (\w+)/g)].map((m) => `${m[1]}_bg.wasm`)
    expect(built.sort()).toEqual(Object.keys(WASM).sort())
    expect(Object.keys(list.modules).sort()).toEqual(Object.keys(WASM).sort())
    for (const [key, c] of Object.entries(list.crates)) expect(Object.values(c.files).join('').length, key).toBeGreaterThan(500)
    const texts = (key: string) => Object.values(list.crates[key].files).join('\n')
    expect(texts('subtle@2.6.1')).toContain('Redistribution and use in source and binary forms')
    expect(texts('foldhash@0.2.0')).toContain("This software is provided 'as-is'")
    expect(texts('minicbor@2.3.1')).toContain('Blue Oak Model License')
    expect(texts('rqrr@0.11.0')).toContain('ISC License')
    expect(texts('tiny-keccak@2.0.2')).toContain('CC0 1.0 Universal')
    expect(texts('unicode-ident@1.0.27')).toContain('UNICODE LICENSE V3')
    // the crates that ship no licence file take their notices, each naming where its text is from
    for (const [key, notice] of Object.entries(RUST_NOTICES)) expect(list.crates[key]?.files, key).toEqual({ [notice]: read(notice) })
    expect(texts('bitcoin_hashes@1.2.0')).toContain('CC0 1.0 Universal')
    expect(texts('embedded-storage@0.3.2')).toContain('Copyright (c) 2020 Mathias Koch')
  })

  it('a crate’s licence files, a folder of them by its files; its notice where it has none; neither fails', () => {
    const dir = mkdtempSync(join(tmpdir(), 'rust-crate-'))
    expect(() => licenceFiles('no-licence@1.0.0', dir, 'core_bg.wasm')).toThrow('no-licence@1.0.0 is compiled into core_bg.wasm without its licence')
    // a notice is for one version: another version of a crate with a notice fails too
    expect(() => licenceFiles('embedded-storage@9.9.9', dir, 'board_bg.wasm')).toThrow('embedded-storage@9.9.9 is compiled into board_bg.wasm without its licence')
    expect(licenceFiles('embedded-storage@0.3.2', dir, 'board_bg.wasm')).toEqual({ 'app/third-party/embedded-storage-0.3.2.txt': read('app/third-party/embedded-storage-0.3.2.txt') })
    mkdirSync(join(dir, 'LICENSES'))
    writeFileSync(join(dir, 'LICENSES', 'MIT.txt'), 'MIT')
    writeFileSync(join(dir, 'UNLICENSE'), 'Unlicense')
    writeFileSync(join(dir, 'README.md'), 'not a licence')
    expect(licenceFiles('embedded-storage@0.3.2', dir, 'board_bg.wasm')).toEqual({ 'LICENSES/MIT.txt': 'MIT', UNLICENSE: 'Unlicense' })
  })

  it('names a crate a module compiles in that the list hasn’t, one it no longer does, and a licence that changed', () => {
    const core = list.modules['core_bg.wasm']
    const now: CrateList = { modules: { ...list.modules, 'core_bg.wasm': [...core.slice(1), 'new-crate@1.0.0'] }, crates: { ...list.crates, 'subtle@2.6.1': { license: 'MIT', files: {} } } }
    expect(differences(list, now)).toEqual([`core_bg.wasm compiles in new-crate@1.0.0, not in the list`, `core_bg.wasm no longer compiles in ${core[0]}`, `subtle@2.6.1's licence changed`])
  })

  it('a build lists the crates of each module it bundles with their licences, and the index names each module’s crates', () => {
    const b = build([], [], [CORE, ADMIN])
    const md = b.text('third-party/rust-crates.md')
    const index = b.text('third-party/README.txt')
    const shipped = new Set([...list.modules['core_bg.wasm'], ...list.modules['admin_bg.wasm']])
    expect(md.match(/^## \S+ \S+ \(.*\)$/gm)).toEqual([...shipped].sort(byName).map((k) => `## ${k.replace('@', ' ')} (${list.crates[k].license})`))
    expect(md).toContain(list.crates['subtle@2.6.1'].files.LICENSE.trim())
    expect(md).toContain(read('app/third-party/rust-bitcoin.txt').trim())
    // the board's crates stay out when its module isn't bundled
    expect(md).not.toContain('## embedded-graphics')
    expect(index).toContain('assets/core_bg-BPMrWT7t.wasm (app/src/wasm/core_bg.wasm, built from core-wasm/): its Rust crates, each with its licence in third-party/rust-crates.md\n  block-buffer 0.10.4 (MIT OR Apache-2.0)\n')
    expect(index).toContain('assets/admin_bg-BWZPArUZ.wasm (app/src/wasm/admin_bg.wasm, built from android/testtool/): its Rust crates')
    expect(index).toContain('  minicbor 2.3.1 (BlueOak-1.0.0)\n')
    expect(index).not.toContain('board_bg')
    // a build with the virtual board carries its crates too
    const vb = build([], [], [CORE, ADMIN, BOARD])
    expect(vb.text('third-party/rust-crates.md')).toContain('## embedded-graphics-core 0.4.1 (MIT OR Apache-2.0)')
    expect(vb.text('third-party/README.txt')).toContain('assets/board_bg-B6AXi2Em.wasm (app/src/wasm/board_bg.wasm, built from hardware/board-signer/wasm/): its Rust crates')
    // no WebAssembly, no list
    expect(build([]).files).not.toContain('third-party/rust-crates.md')
  })

  it('fails for a module not in the list, and for a crate in the list without a licence', () => {
    expect(() => build([], [], [wasmAsset('other_bg', 'Ab_-1234')])).toThrow("assets/other_bg-Ab_-1234.wasm is bundled without its Rust crates' licences: add other_bg.wasm to WASM")
    const bundle = { [CORE.fileName]: CORE } as never
    const none: CrateList = { modules: list.modules, crates: { ...list.crates, 'subtle@2.6.1': { license: 'BSD-3-Clause', files: {} } } }
    expect(() => rustCrates(bundle, none)).toThrow('subtle@2.6.1 is compiled in without its licence')
    const missing: CrateList = { modules: { ...list.modules, 'core_bg.wasm': [...list.modules['core_bg.wasm'], 'new-crate@1.0.0'] }, crates: list.crates }
    expect(() => rustCrates(bundle, missing)).toThrow('new-crate@1.0.0 is compiled in without its licence')
  })
})
