// Local candidate only. No environment variable may grant release approval.
import candidate from '../../contracts/flat-owner.json'
import { CHAINS } from '../src/lib/chains'

function selected(value: string | undefined, mainnet: boolean): number[] {
  if (!value?.trim()) return []
  const ids = value.split(',').map((x) => {
    const id = Number(x)
    if (!/^\s*\d+\s*$/.test(x) || !CHAINS.some((c) => c.id === id && !!c.mainnet === mainnet)) {
      throw new Error(mainnet ? 'MAINNETS_ON accepts only 1, 10 and 42161' : 'CHAINS_ON accepts only known testnet IDs')
    }
    return id
  })
  // Registry order is also the extension's initial network order.
  return CHAINS.filter((c) => ids.includes(c.id)).map((c) => c.id)
}

export async function buildNetworks(env: NodeJS.ProcessEnv, command: string, mode: string, manifest = candidate) {
  const testnets = selected(env.CHAINS_ON, false)
  const mainnets = selected(env.MAINNETS_ON, true)
  if (mainnets.length) {
    if (env.COMPANION_PHONE === '1') throw new Error('The experimental phone companion is testnet only')
    if (testnets.length) throw new Error('Do not mix MAINNETS_ON with CHAINS_ON')
    if (command !== 'build' || mode !== 'production' || env.VIRTUAL_BOARD === '1') throw new Error('MAINNETS_ON requires a production build without a virtual board')
    if (!env.RELAYER_URL || new URL(env.RELAYER_URL).protocol !== 'https:') throw new Error('MAINNETS_ON requires an HTTPS RELAYER_URL')
    throw new Error('Public deployment is disabled for this candidate.')
  }
  const chains = manifest.chains
  if (manifest.status !== 'local-only' || !chains || Object.keys(chains).length !== 3 ||
      (['1', '10', '42161'] as const).some(id => chains[id]?.deploy !== false || chains[id]?.verified !== false))
    throw new Error('Expected a local-only deployment manifest with all release flags disabled.')
  const ids = CHAINS.filter(c => !c.mainnet && (c.enabled || testnets.includes(c.id))).map(c => c.id)
  return { testnets, mainnets, ids }
}
