import { useState } from 'preact/hooks'
import type { Hex } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import type * as AdminWasm from '../wasm/admin.js'
import { adminWasm } from '../lib/admin'
import { flatMember } from '../lib/flat-address'
import { flatBootstrap } from '../lib/flat-bootstrap'
import { askPhone } from '../lib/signer-exchange'
import { readSetupCode, signerRequest } from '../lib/signer-request'
import { Addr, ErrorLine, Panel, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { CodeReader } from './reader'
import { SignerExchange } from './signer-exchange'

/** Both directions of the signer phone's codes, on the local chain's test page only: read the
 * phone's setup code, then have it sign a change that is checked here and never sent. */
export function SignerTest() {
  const { env } = useWallet()
  const act = useAction()
  const [setup, setSetup] = useState<AdminWasm.Answer>()
  const [progress, setProgress] = useState('')
  const [manager, setManager] = useState<Hex>()
  const [signed, setSigned] = useState<Hex>()

  function start() {
    void act.run(async () => {
      const { Answer } = await adminWasm()
      setSigned(undefined)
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
  function ask() {
    void act.run(async () => {
      setSigned(undefined)
      const { owner } = flatMember(manager!)
      const { plan, stamp } = flatBootstrap(31337, owner, manifest.profiles.leanSphincsF.id as Hex, manager!)
      const deadline = BigInt(Math.floor(Date.now() / 1000)) + 3600n
      const reply = await askPhone(env, signerRequest({
        kind: 'configure', chain: 31337, genesis: manager!, plan, stamp, deadline,
        signer: { profile: 'leanSphincsF', material: manager! }, profile: 'leanSphincsOriginal', enable: true,
      }))
      setSigned(reply.proofs[0].digest)
    })
  }

  return (
    <Panel title="Test an offline signer phone">
      <p>Read a phone’s setup code, then ask it for one signature. The signature is checked here and never sent.</p>
      {setup
        ? <CodeReader what="its setup code" onText={take} progress={progress} testid="signer-setup-reader" />
        : <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={start} data-testid="signer-setup">Read the setup code</button>}
      {manager && <>
        <Addr value={manager} label="The phone’s public key" testid="signer-manager" />
        <button type="button" class="btn btn--secondary" disabled={act.busy} onClick={ask} data-testid="signer-ask">Ask the phone to sign</button>
      </>}
      {signed && <p class="okline" data-testid="signer-verified" data-value={signed}>The phone’s signature holds.</p>}
      <ErrorLine error={act.error} />
      <SignerExchange db={env.db} />
    </Panel>
  )
}
