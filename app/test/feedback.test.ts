import { afterEach, describe, expect, it, vi } from 'vitest'
import { feedbackDetails, feedbackEnv, feedbackUrl } from '../src/feedback'
import { enabledChains } from '../src/lib/chains'

const FORM = 'https://github.com/winterlock-eth/winterlock/issues/new?template=tester-feedback.yml'
const SEPOLIA = [{ name: 'Sepolia' }]
const CHROME_MAC = 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36'
const CHROME_BRANDS = [
  { brand: 'Google Chrome', version: '131' },
  { brand: 'Chromium', version: '131' },
  { brand: 'Not_A Brand', version: '24' },
]
const FIREFOX_LINUX = 'Mozilla/5.0 (X11; Linux x86_64; rv:133.0) Gecko/20100101 Firefox/133.0'
const SAFE = '0x1234567890abcdef1234567890abcdef12345678'

describe('the details for the form', () => {
  it('names Chrome and macOS from userAgentData', () => {
    const details = feedbackDetails({
      version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA, userAgent: CHROME_MAC,
      userAgentData: { brands: CHROME_BRANDS, platform: 'macOS' },
    })
    expect(details).toBe('Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia); Chrome 131 on macOS')
  })

  it('names Chrome and macOS from the user agent without userAgentData', () => {
    expect(feedbackDetails({ version: '0.4.0 (1a2b3c4d5e6f)', networks: SEPOLIA, userAgent: CHROME_MAC }))
      .toBe('Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia); Chrome 131 on macOS')
  })

  it('names Firefox and Linux from the user agent, with the manifest version alone', () => {
    expect(feedbackDetails({ version: '0.4.0', networks: SEPOLIA, userAgent: FIREFOX_LINUX }))
      .toBe('Winterlock 0.4.0, testnet build (Sepolia); Firefox 133 on Linux')
  })

  it('takes the browser from its brands and the system from the user agent when the platform is empty', () => {
    expect(feedbackDetails({
      networks: SEPOLIA, userAgent: CHROME_MAC,
      userAgentData: { brands: [{ brand: 'Not)A;Brand', version: '8' }, { brand: 'Chromium', version: '131' }], platform: '' },
    })).toBe('Winterlock web app, testnet build (Sepolia); Chromium 131 on macOS')
  })

  it('names a mainnet build and its networks', () => {
    const networks = [{ name: 'Ethereum', mainnet: true }, { name: 'Arbitrum One', mainnet: true }]
    expect(feedbackDetails({ version: '0.5.0', networks, userAgent: FIREFOX_LINUX }))
      .toBe('Winterlock 0.5.0, mainnet build (Ethereum, Arbitrum One); Firefox 133 on Linux')
  })

  it('never carries the full user agent', () => {
    const details = feedbackDetails({ version: '0.4.0', networks: SEPOLIA, userAgent: CHROME_MAC })
    expect(details).not.toContain('Mozilla')
    expect(details).not.toContain('10_15_7')
  })
})

describe('the link', () => {
  it('fills in only the version field of the fixed form', () => {
    const details = 'Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (Sepolia); Chrome 131 on macOS'
    const url = feedbackUrl(details)
    expect(url).toBe(`${FORM}&version=Winterlock%200.4.0%20(1a2b3c4d5e6f)%2C%20testnet%20build%20(Sepolia)%3B%20Chrome%20131%20on%20macOS`)
    const u = new URL(url)
    expect(`${u.origin}${u.pathname}`).toBe('https://github.com/winterlock-eth/winterlock/issues/new')
    expect([...u.searchParams.keys()]).toEqual(['template', 'version'])
    expect(u.searchParams.get('template')).toBe('tester-feedback.yml')
    expect(u.searchParams.get('version')).toBe(details)
    expect(u.hash).toBe('')
  })

  describe('from the extension page itself', () => {
    afterEach(() => vi.unstubAllGlobals())

    it('carries no route, address or page parameter', () => {
      vi.stubGlobal('location', {
        protocol: 'chrome-extension:', host: 'abcdefghijklmnop', search: '?private=never-share',
        hash: `#/safe/11155111/${SAFE}/send`, href: `chrome-extension://abcdefghijklmnop/index.html?private=never-share#/safe/11155111/${SAFE}/send`,
      })
      vi.stubGlobal('chrome', { runtime: { getManifest: () => ({ version: '0.4.0', version_name: '0.4.0 (1a2b3c4d5e6f)' }) } })
      vi.stubGlobal('navigator', { userAgent: CHROME_MAC, userAgentData: { brands: CHROME_BRANDS, platform: 'macOS', mobile: false } })
      const details = feedbackDetails(feedbackEnv())
      const networks = enabledChains().map((c) => c.name).join(', ')
      expect(details).toBe(`Winterlock 0.4.0 (1a2b3c4d5e6f), testnet build (${networks}); Chrome 131 on macOS`)
      const url = feedbackUrl(details)
      for (const leak of [SAFE.slice(2), '0x', 'safe', 'send', 'never-share', 'chrome-extension', 'abcdefghijklmnop', '#'])
        expect(url.toLowerCase()).not.toContain(leak)
    })
  })
})
