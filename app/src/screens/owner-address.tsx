import { getAddress } from 'viem'

export function OwnerAddress(props: { address: string; testid?: string }) {
  const value = getAddress(props.address)
  const h = value.slice(2)
  return (
    <p class="owner-address" data-testid={props.testid ?? 'owner-address'} data-value={value}>
      <code>
        <span class="dim">0x</span>
        <strong>{h.slice(0, 8)}</strong> <span class="dim">{h.slice(8, 32)}</span> <strong>{h.slice(32)}</strong>
      </code>
    </p>
  )
}
