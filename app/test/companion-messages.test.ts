// The same disposable requests go through the Android Kotlin QR scanner, signature checks and
// the browser's Wasm reply collector. This side starts from actual dapp parameters.
import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { concatBytes, getAddress, hashMessage, hexToBytes } from 'viem'
import { messageFields } from '../src/lib/companion'
import { personalMessage, typedMessage } from '../src/lib/dapp-ext'
import { CompanionAnswer, initSync } from '../src/wasm/admin.js'

const safe = getAddress('0x' + '07'.repeat(20))
const site = 'https://test.example'
const chain = 11155111
const fixture = (name: string) => readFileSync(new URL(`../../android/rust/fixtures/${name}`, import.meta.url), 'utf8').trim().split('\n')

describe('phone signing requests', () => {
  it('encodes the same full message fields as both Android test vectors', () => {
    initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
    const [personal, typed] = fixture('companion-actions.txt')
    const hex = fixture('companion-header.hex')[0]
    const header = hexToBytes(`0x${hex}`)
    expect(header).toHaveLength(87)
    const mail = {
      primaryType: 'Mail',
      types: { Mail: [{ name: 'to', type: 'address' }, { name: 'contents', type: 'string' }] },
      domain: { name: 'A dapp', version: '1', chainId: chain },
      message: { to: safe, contents: 'Hello from a test page' },
    }
    const a = personalMessage(['Sign in to Winterlock test', safe], safe)
    const b = typedMessage([safe, mail], safe, chain)
    for (const [kind, request, expected] of [[2, a, personal], [3, b, typed]] as const) {
      header[1] = kind
      const raw = concatBytes([header, messageFields(chain, site, request.hash, request.view)])
      const collector = new CompanionAnswer(raw)
      try { expect(collector.qr().toLowerCase()).toEqual(expected.toLowerCase()) } finally { collector.free() }
    }
  })

  it('refuses binary, hidden, mismatched and 32-byte personal messages', () => {
    for (const text of ['!', '12345678'.repeat(4), 'look\u200bhere', '']) {
      const hash = hashMessage(text === '!' ? 'different' : text)
      expect(() => messageFields(chain, site, hash, { text })).toThrow()
    }
    expect(() => messageFields(chain, site, hashMessage('message'), { hex: '0x00' })).toThrow()
  })
})
