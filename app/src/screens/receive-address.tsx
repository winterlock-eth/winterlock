import { QUORUM_WORDS } from '../lib/signing-quorum'
import type { Address } from 'viem'
import { AddrBlocks, AddrPic, CopyButton, Qr } from '../ui'

/** One explicit network, with the same full address in text, QR and copy. */
export function ReceiveAddress({ safe, name, network, verifiedQuorum, move = false }: { safe: Address; name: string; network: string; verifiedQuorum?: boolean; move?: boolean }) {
  return (
    <section class="receive" aria-label={`${name}’s address`}>
      <div class="note note--pending receive__network">
        <p class="receive__network-name">{network}</p>
        <p class="receive__network-line" data-testid="receive-network">Send only on {network}.</p>
      </div>
      <div class="receive__poster">
        <Qr text={safe} label={`${name}’s address as a QR code`} small={move} />
        <div class="receive__strata stratum--bleed" aria-hidden="true" />
      </div>
      <div class="receive__address">
        <div class="addr-pic-row">
          <AddrPic address={safe} size={32} hash={verifiedQuorum} />
          {verifiedQuorum && <span class="sr-only">{QUORUM_WORDS}</span>}
          <AddrBlocks value={safe} testid="receive-address" />
        </div>
        <CopyButton text={safe} primary={!move} />
      </div>
    </section>
  )
}
