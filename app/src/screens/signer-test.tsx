import { useState } from 'preact/hooks'
import { type Hex, parseEther, stringToHex, zeroAddress, zeroHash } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import type * as AdminWasm from '../wasm/admin.js'
import { adminWasm } from '../lib/admin'
import { flatWallet } from '../lib/flat-address'
import { EMPTY_HEAD, flatBootstrap } from '../lib/flat-bootstrap'
import { DEVICE } from '../lib/flat-owner'
import { safeTx } from '../lib/safe'
import { askPhone } from '../lib/signer-exchange'
import { type SignerAsk, readSetupCode, signerRequest } from '../lib/signer-request'
import { PROXY_CREATION_CODE } from '../lib/solo'
import { Addr, ErrorLine, Panel, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { CodeReader } from './reader'
import { SignerExchange } from './signer-exchange'

// Sepolia: the phone's ordinary builds refuse the local chain. No chain is read or written here.
const CHAIN = 11155111
const F = manifest.profiles.leanSphincsF.id as Hex
const VOTES = { payment: 'a payment', message: 'a message', typed: 'a typed message' }

/** Both directions of the signer phone's codes, on the local test page only: read the phone's
 * setup code, pair it, and have it sign samples. Signatures are checked here and never sent. */
export function SignerTest() {
  const { env } = useWallet()
  const act = useAction()
  const [setup, setSetup] = useState<AdminWasm.Answer>()
  const [progress, setProgress] = useState('')
  const [manager, setManager] = useState<Hex>()
  const [payKey, setPayKey] = useState<Hex>()
  const [signed, setSigned] = useState<{ what: string; digests: Hex[] }>()

  function start() {
    void act.run(async () => {
      const { Answer } = await adminWasm()
      setSigned(undefined)
      setPayKey(undefined)
      setManager(undefined)
      setProgress('')
      setSetup(new Answer())
    })
  }
  function take(text: string) {
    const { have, of, done } = JSON.parse(setup!.take(text))
    setProgress(`${have} of ${of} parts`)
    if (!done) return false
    const bytes = setup!.bytes()
    setSetup(undefined)
    setup!.free()
    act.setError(null)
    try {
      setManager(readSetupCode(bytes))
    } catch (e) {
      act.setError((e as Error).message)
    }
    return true
  }
  function sample(what: string): SignerAsk {
    const { owner, safe } = flatWallet(manager!, PROXY_CREATION_CODE)
    const first = flatBootstrap(CHAIN, owner, F, manager!)
    const common = { chain: CHAIN, genesis: manager!, plan: first.plan }
    if (what === 'pairing') return {
      ...common, kind: 'grant', holder: 'phone', row: DEVICE, head: EMPTY_HEAD, retire: false, scope: safe, rights: 24,
      profile: 'leanSphincsF', material: zeroHash, stamp: first.stamp, signer: { profile: 'leanSphincsF', material: manager! },
      deadline: BigInt(Math.floor(Date.now() / 1000)) + 3600n,
    }
    const stamp = first.grantStamp(DEVICE, EMPTY_HEAD, { profile: F, material: payKey!, scope: safe, start: 0n, height: 0, rights: 24 })
    const site = 'https://test.example'
    const to = `0x${'22'.repeat(20)}` as const
    return {
      ...common, row: DEVICE, stamp, safe, key: payKey!,
      ...(what === 'payment' ? { content: safeTx({ to, value: parseEther('0.01'), nonce: 0n }) }
        : what === 'message' ? { site, content: { method: 'personal_sign', params: [stringToHex('Hello from a test page'), safe] } }
        : { site, content: { method: 'eth_signTypedData_v4', params: [safe, {
            types: { Order: [{ name: 'to', type: 'address' }, { name: 'amounts', type: 'uint256[]' }, { name: 'note', type: 'string' }] },
            primaryType: 'Order', domain: { name: 'A test page', chainId: CHAIN, verifyingContract: zeroAddress },
            message: { to, amounts: [1, '340282366920938463463374607431768211456'], note: 'für dich' },
          }] } }),
    }
  }
  function ask(what: string) {
    void act.run(async () => {
      setSigned(undefined)
      const reply = await askPhone(env, signerRequest(sample(what)))
      if (reply.material) setPayKey(reply.material)
      setSigned({ what, digests: reply.proofs.map(p => p.digest) })
    })
  }

  return (
    <Panel title="Test an offline signer phone">
      <p>Read a phone’s setup code, pair it, then ask it to sign. The signatures are checked here and never sent.</p>
      {setup
        ? <CodeReader what="its setup code" onText={take} progress={progress} testid="signer-setup-reader" />
        : <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={start} data-testid="signer-setup">Read the setup code</button>}
      {manager && <>
        <Addr value={manager} label="The phone’s public key" testid="signer-manager" />
        <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={() => ask('pairing')} data-testid="signer-ask-pairing">Ask for a payment key</button>
      </>}
      {payKey && Object.entries(VOTES).map(([what, words]) => (
        <button key={what} type="button" class="btn btn--secondary" disabled={act.busy} onClick={() => ask(what)} data-testid={`signer-ask-${what}`}>Ask to sign {words}</button>
      ))}
      {signed && <p class="okline" data-testid="signer-verified" data-what={signed.what} data-value={signed.digests.join(' ')}>The phone’s reply holds.</p>}
      <ErrorLine error={act.error} />
      <SignerExchange db={env.db} />
    </Panel>
  )
}
