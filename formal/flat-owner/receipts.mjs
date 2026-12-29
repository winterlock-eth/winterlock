// Test oracle for isolated Anvil transactions with a single member emitter.
// Reconstruct the ordered receipt bytes from the fixture inputs and compare
// the stored stamp separately. Real callers also need canonical finalized logs.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createRequire } from 'node:module'

const { concatHex, keccak256, padHex, stringToHex, toHex, zeroAddress, zeroHash } =
  createRequire(new URL('../../app/package.json', import.meta.url))('viem')
const tag = name => keccak256(stringToHex(name))
const word = value => padHex(typeof value === 'string' ? value.toLowerCase() : toHex(value), { size: 32 })
const pack = (...args) => concatHex(args.map(word))
const hash = (...args) => keccak256(pack(...args))
export const fact = (role, profile) => hash(tag('Winterlock.fact.v1'), role, profile)
const event = (signature, indexed, ...data) => ({
  topics: [tag(signature), ...indexed.map(word)], data: pack(...data),
})
const configured = (id, enable = true) => event('Configured(bytes32,bool)', [id], enable ? 1 : 0)
const written = (row, stamp, key) =>
  event('Written(uint128,bytes32,(bytes32,bytes32,address,uint64,uint8,uint8))', [row, stamp], ...key)
const read = name => JSON.parse(readFileSync(new URL('../../contracts/' + name, import.meta.url)))
const { leanSphincsF, d6 } = read('flat-owner.json').profiles
const lean160 = read('flat-leansphincs-160.json').profile
// The built-in key types are named by their adapter, any other by the end of its profile's ID.
const adapters = new Map([leanSphincsF, lean160, d6].map(p => [p.id.toLowerCase(), p.adapter]))
const signer = (name, member, [profile, material, , , , rights]) => {
  const { topics } = event(name + '(address,bytes32,address,bytes12)',
    [member, material, adapters.get(profile.toLowerCase()) ?? '0x' + profile.slice(-40)])
  return { topics, data: concatHex([padHex(toHex(rights), { size: 12 }), padHex('0x', { size: 20 })]) }
}
const binding = tag('Winterlock.registration.v1')
const history = tag('Winterlock.history.v3')

// Installed dates each registration by its block's timestamp. Receipts do not carry it.
export async function stamped(client, receipt) {
  return { ...receipt, timestamp: (await client.getBlock({ blockNumber: receipt.blockNumber })).timestamp }
}

export function journal(chain, member) {
  let domain
  const heads = new Map()
  const live = new Map() // row => key
  function expect(receipt, ...events) {
    assert.equal(receipt.status, 'success')
    assert.deepEqual(receipt.logs.map(({ address, topics, data }) => {
      assert.equal(address.toLowerCase(), member.toLowerCase())
      return { topics, data }
    }), events)
  }
  function advance(row, key) {
    const group = row >> 64n
    const [old, epoch, writes] = heads.get(group) ?? [zeroHash, 0n, 0n]
    const head = [hash(tag('Winterlock.write.v1'), old, epoch, writes, row, ...key), epoch, writes + 1n]
    heads.set(group, head)
    return head
  }
  function install(receipt, row, key, prior, authority, acceptance, ...prefix) {
    if (live.has(row)) prefix.push(signer('SignerRemoved', member, live.get(row)))
    live.set(row, key)
    const context = hash(domain, row, ...advance(row, key))
    const stamp = hash(binding, prior, context, authority, acceptance)
    // The caller attaches the including block's timestamp (see stamped below).
    assert.equal(typeof receipt.timestamp, 'bigint', 'attach the block timestamp to the receipt')
    expect(receipt, ...prefix,
      event('Installed(bytes32,bytes32,bytes32,bytes32,bytes32,uint256)', [stamp, prior], context, authority, acceptance, receipt.timestamp),
      written(row, stamp, key), signer('SignerAdded', member, key))
    const opening = receipt.logs[prefix.length].data
    assert.equal(opening.length, 2 + 128 * 2)
    return { stamp, opening }
  }
  return {
    install,
    begin(receipt, plan, prior = zeroHash, issuerProfile) {
      const [era, row, profile, material] = plan
      const planHash = hash(...plan)
      domain = hash(tag('Winterlock.flat.v1'), chain, member, planHash)
      heads.clear()
      live.clear()
      const admitted = issuerProfile ? [profile] : [profile, lean160.id]
      return install(receipt, row, [profile, material, zeroAddress, 0n, 0, 3], prior,
        issuerProfile ? fact(3, issuerProfile) : fact(0, profile),
        issuerProfile ? fact(4, profile) : zeroHash,
        event('Reset(uint64,bytes32)', [era, planHash]), ...admitted.map(id => configured(id)))
    },
    configure(receipt, id, enable = true) {
      expect(receipt, configured(id, enable))
    },
    clear(receipt, row) {
      const blank = [zeroHash, zeroHash, zeroAddress, 0n, 0, 0]
      advance(row, blank)
      expect(receipt, written(row, zeroHash, blank), signer('SignerRemoved', member, live.get(row)))
      live.delete(row)
    },
    retire(receipt, group) {
      const epoch = (heads.get(group)?.[1] ?? 0n) + 1n
      expect(receipt, event('GroupRetired(uint64,uint64)', [group], epoch))
      heads.set(group, [zeroHash, epoch, 0n])
      for (const row of live.keys()) if (row >> 64n === group) live.delete(row)
    },
  }
}

// Replay just the selected predecessor chain, using only the actual log data.
export function evidence(links, stamp, root) {
  let prior = zeroHash
  let dated = zeroHash
  const openings = links.map(({ opening }) => {
    assert.equal(opening.length, 2 + 128 * 2)
    prior = keccak256(concatHex([binding, prior, opening.slice(0, -64)]))
    dated = hash(history, dated, prior, '0x' + opening.slice(-64))
    return opening
  })
  assert.equal(prior, stamp)
  assert.equal(dated, root)
  return concatHex(openings)
}
