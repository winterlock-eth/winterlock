// Test oracle for isolated Anvil transactions with a single member emitter.
// Reconstruct the ordered receipt bytes from the fixture inputs and compare
// the stored stamp separately. Real callers also need canonical finalized logs.
import assert from 'node:assert/strict'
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
const binding = tag('Winterlock.registration.v1')

export function journal(chain, member) {
  let domain
  const heads = new Map()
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
    const context = hash(domain, row, ...advance(row, key))
    const stamp = hash(binding, prior, context, authority, acceptance)
    expect(receipt, ...prefix,
      event('Installed(bytes32,bytes32,bytes32,bytes32,bytes32)', [stamp, prior], context, authority, acceptance),
      written(row, stamp, key))
    const opening = receipt.logs[prefix.length].data
    assert.equal(opening.length, 2 + 96 * 2)
    return { stamp, opening }
  }
  return {
    install,
    begin(receipt, plan, prior = zeroHash, issuerProfile) {
      const [era, row, profile, material] = plan
      const planHash = hash(...plan)
      domain = hash(tag('Winterlock.flat.v1'), chain, member, planHash)
      heads.clear()
      return install(receipt, row, [profile, material, zeroAddress, 0n, 0, 3], prior,
        issuerProfile ? fact(3, issuerProfile) : fact(0, profile),
        issuerProfile ? fact(4, profile) : zeroHash,
        event('Reset(uint64,bytes32)', [era, planHash]), configured(profile))
    },
    configure(receipt, id, enable = true) {
      expect(receipt, configured(id, enable))
    },
    clear(receipt, row) {
      const blank = [zeroHash, zeroHash, zeroAddress, 0n, 0, 0]
      advance(row, blank)
      expect(receipt, written(row, zeroHash, blank))
    },
    retire(receipt, group) {
      const epoch = (heads.get(group)?.[1] ?? 0n) + 1n
      expect(receipt, event('GroupRetired(uint64,uint64)', [group], epoch))
      heads.set(group, [zeroHash, epoch, 0n])
    },
  }
}

// Replay just the selected predecessor chain, using only the actual log data.
export function evidence(links, stamp) {
  const openings = links.map(link => link.opening)
  const result = openings.reduce((prior, data) => keccak256(concatHex([binding, prior, data])), zeroHash)
  assert.equal(result, stamp)
  return concatHex(openings)
}
