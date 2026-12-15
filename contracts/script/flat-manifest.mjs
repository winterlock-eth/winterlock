// Rebuild the local candidate from Forge artifacts. Generation always disables
// release, even if a future manifest contains approvals.
import assert from 'node:assert/strict'
import { readFileSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const { concatHex, encodeAbiParameters, encodeDeployData, getContractAddress, keccak256,
  parseAbiParameters, stringToHex, zeroHash } = require('viem')
const tag = text => keccak256(stringToHex(text))
const deployer = '0x4e59b44847b379578588920cA78FbF26c0B4956C'
const deployerRuntimeKeccak256 = keccak256('0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3')
const fixture = new URL('../test/fixtures/leansphincs-f-core.json', import.meta.url)
const vector = JSON.parse(readFileSync(fixture)).vectors[0]
const material = concatHex([vector.pkRoot.slice(0, 34), vector.pkSeed.slice(0, 34)])

function artifact(name, source = name) {
  return JSON.parse(readFileSync(new URL('../out/' + source + '.sol/' + name + '.json', import.meta.url)))
}
const predict = (salt, bytecode) => getContractAddress({ opcode: 'CREATE2', from: deployer, salt, bytecode })
function shared(name, saltLabel, args = [], source) {
  const built = artifact(name, source)
  const salt = tag(saltLabel)
  const initCode = encodeDeployData({ abi: built.abi, bytecode: built.bytecode.object, args })
  return { address: predict(salt, initCode), salt, runtimeKeccak256: keccak256(built.deployedBytecode.object) }
}
function profile(adapter, dependency, oneTime) {
  const parameters = zeroHash
  const runtime = adapter.runtimeKeccak256
  const dependencyRuntime = dependency.runtimeKeccak256
  const id = keccak256(encodeAbiParameters(
    parseAbiParameters('bytes32, address, bytes32, address, bytes32, bytes32, bool'),
    [tag('Winterlock.profile.v1'), adapter.address, runtime, dependency.address, dependencyRuntime, parameters, oneTime]))
  return { id, adapter: adapter.address, runtime, dependency: dependency.address, dependencyRuntime, parameters, oneTime }
}

const LeanSphincsFVerifier = shared('LeanSphincsFVerifier', 'Winterlock.leansphincs-f-verifier.v1')
const LeanSphincsAsm = shared('LeanSphincsAsm', 'Winterlock.leansphincs-original-verifier.v1')
const WotsVerifierD6 = shared('WotsVerifierD6', 'Winterlock.wots-verifier-d6.v3')
const LeanSphincsProfile = shared('LeanSphincsProfile', 'Winterlock.flat.lean-sphincs-f.v1', [], 'Profiles')
const LeanSphincsOriginalProfile = shared('LeanSphincsOriginalProfile', 'Winterlock.flat.lean-sphincs-original.v1', [], 'Profiles')
const D6Profile = shared('D6Profile', 'Winterlock.flat.d6.v1', [], 'Profiles')
const leanSphincsF = profile(LeanSphincsProfile, LeanSphincsFVerifier, false)
const leanSphincsOriginal = profile(LeanSphincsOriginalProfile, LeanSphincsAsm, false)
const d6 = profile(D6Profile, WotsVerifierD6, true)
// The implementation has no genesis of its own and takes no constructor arguments.
const FlatSafeOwner = shared('FlatSafeOwner', 'Winterlock.flat.implementation.v1')
const member = artifact('FlatMember')
const initCode = encodeDeployData({ abi: member.abi, bytecode: member.bytecode.object,
  args: [FlatSafeOwner.address, material] })
assert(initCode.endsWith(material.slice(2)))
const salt = tag('Winterlock.flat.member.v1')
// A member's runtime is this proxy followed by its 32-byte genesis key.
const runtimePrefix = concatHex(['0x363d3d373d3d3d363d73', FlatSafeOwner.address.toLowerCase(), '0x5af43d82803e903d91602b57fd5bf3'])
const manifest = {
  status: 'local-only',
  chains: Object.fromEntries([1, 8453, 42161].map(id => [id, { deploy: false, verified: false }])),
  deployer, deployerRuntimeKeccak256,
  contracts: { LeanSphincsFVerifier, LeanSphincsAsm, WotsVerifierD6,
    LeanSphincsProfile, LeanSphincsOriginalProfile, D6Profile, FlatSafeOwner },
  profiles: { leanSphincsF, leanSphincsOriginal, d6 },
  member: { salt, runtimePrefix, runtimePrefixKeccak256: keccak256(runtimePrefix),
    example: { material, address: predict(salt, initCode), runtimeKeccak256: keccak256(concatHex([runtimePrefix, material])) },
    initCodePrefix: initCode.slice(0, -64) }
}
const path = new URL('../flat-owner.json', import.meta.url)
if (process.argv[2] === '--write') writeFileSync(path, JSON.stringify(manifest, null, 2) + '\n')
else {
  assert(process.argv.length === 2, 'usage: node contracts/script/flat-manifest.mjs [--write]')
  assert.deepEqual(JSON.parse(readFileSync(path)), manifest, 'flat-owner.json differs from the compiled candidate')
}
console.log('Flat member fixture', manifest.member.example.address)
