import { describe, expect, it } from 'vitest'
import candidate from '../../contracts/flat-owner.json'
import { buildNetworks } from '../scripts/build-networks'
import { chainById, chainOn } from '../src/lib/chains'

const release = { MAINNETS_ON: '1,10,42161', RELAYER_URL: 'https://relay.example' }

describe('extension network selection', () => {
  it('keeps testnet builds isolated from mainnets', async () => {
    expect((await buildNetworks({}, 'build', 'production')).ids).toEqual([11155111])
    expect((await buildNetworks({ CHAINS_ON: '421614,11155420' }, 'serve', 'development')).ids).toEqual([11155111, 421614, 11155420])
    for (const id of [1, 10, 42161]) {
      expect(chainOn({ ...chainById(id), enabled: true })).toBe(false)
      await expect(buildNetworks({ CHAINS_ON: String(id) }, 'build', 'production')).rejects.toThrow('testnet')
    }
    await expect(buildNetworks({ ...release, MAINNETS_ON: '11155111' }, 'build', 'production')).rejects.toThrow('MAINNETS_ON')
    await expect(buildNetworks({ ...release, CHAINS_ON: '421614' }, 'build', 'production')).rejects.toThrow('mix')
    await expect(buildNetworks({ ...release, COMPANION_PHONE: '1' }, 'build', 'production')).rejects.toThrow('testnet only')
    await expect(buildNetworks({ ...release, VIRTUAL_BOARD: '1' }, 'build', 'production')).rejects.toThrow('virtual board')
    await expect(buildNetworks(release, 'serve', 'production')).rejects.toThrow('production build')
    await expect(buildNetworks({ ...release, RELAYER_URL: 'http://localhost' }, 'build', 'production')).rejects.toThrow('HTTPS')
  })

  it('refuses public builds even with an HTTPS relayer and edited approval flags', async () => {
    await expect(buildNetworks(release, 'build', 'production')).rejects.toThrow('disabled')
    for (const id of ['1', '10', '42161'] as const) {
      const altered = structuredClone(candidate)
      altered.chains[id].deploy = altered.chains[id].verified = true
      await expect(buildNetworks({ ...release, MAINNETS_ON: id }, 'build', 'production', altered)).rejects.toThrow('disabled')
      await expect(buildNetworks({}, 'build', 'production', altered)).rejects.toThrow('local-only')
    }
    const missing = structuredClone(candidate)
    Reflect.deleteProperty(missing.chains, '10')
    await expect(buildNetworks({}, 'build', 'production', missing)).rejects.toThrow('local-only')
    await expect(buildNetworks({}, 'serve', 'development', { ...candidate, status: 'approved' })).rejects.toThrow('local-only')
  })
})
