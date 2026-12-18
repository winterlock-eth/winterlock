// A Safe's other ways in, read from the chain when a Safe is joined and on its screen: its modules
// (getModulesPaginated), its guard, its module guard (Safe v1.5.0) and its fallback handler (Safe's
// storage slots). Each that isn't the default is said plainly (screens/guards.tsx). The default:
// no module, no guard, and Safe's CompatibilityFallbackHandler as Safe's app and this app set it
// (lib/solo.ts). Nothing here says what a module, guard or handler does: only what it is. Its
// version too: the proxy's code and the singleton it keeps, for the setup the wallet signs for
// (setupRefusal: Safe's v1.4.1 L2 behind its v1.4.1 proxy, Safe's v1.4.1 handler and nothing else).
//
// The slots are keccak256 of Safe's names for them (GuardManager, FallbackManager, ModuleManager in
// Safe's contracts). The handlers' addresses are Safe's releases as safe-global/safe-deployments
// (MIT) lists them, the same as the exposure check's (exposure/src/lib/known.ts, read 2026-11-16).

import { type Address, type Hex, getAddress, isAddressEqual, keccak256, parseAbi, zeroAddress } from 'viem'
import type { Ctx } from './chain'
import { SAFE_141, SAFE_141_CODE } from './solo'

export const SLOTS = {
  /** keccak256("guard_manager.guard.address"), Safe 1.3.0 and later */
  guard: '0x4a204f620c8c5ccdca3fd54d003badd85ba500436a431f0cbda4f558c93c34c8',
  /** keccak256("fallback_manager.handler.address"), Safe 1.1.0 and later */
  fallbackHandler: '0x6c9a6c4a39284e37ed1cf53d337577d14212a4870fb976a4366c693b939918d5',
  /** keccak256("module_manager.module_guard.address"), Safe 1.5.0 */
  moduleGuard: '0xb104e0b93118902c651344349b610029d694cfdec91c589c91ebafbcd0289947',
} as const satisfies Record<string, Hex>

/** Safe's CompatibilityFallbackHandler, by release: the default fallback handler. */
export const DEFAULT_HANDLERS: Readonly<Record<string, string>> = {
  '0xf48f2b2d2a534e402487b3ee7c18c33aec0fe5e4': '1.3.0',
  '0x017062a1de2fe6b99be3d9d37841fed19f573804': '1.3.0',
  '0xfd0732dc9e303f09fcef3a7388ad10a83459ec99': '1.4.1',
  '0x3efcbb83a4a7afcb4f68d501e2c2203a38be77f4': '1.5.0',
}

/**
 * Safe's CompatibilityFallbackHandler for each Safe version: its canonical address and the
 * keccak256 of its runtime code, as safe-global/safe-deployments lists them under
 * "deployments.canonical" in src/assets/v<version>/compatibility_fallback_handler.json, release
 * v1.37.68 (https://github.com/safe-global/safe-deployments, commit
 * 9884ff9a5d533f8676d032a6cc34100cfa80deb9; MIT). On 2026-12-11 the code at each address on
 * Sepolia and on Arbitrum One hashed to these (eth_getCode over their public RPCs).
 */
export const DEFAULT_HANDLER: Readonly<Record<string, { address: Address; codeHash: Hex }>> = {
  '1.3.0': { address: getAddress('0xf48f2B2d2a534e402487b3ee7C18c33Aec0Fe5e4'), codeHash: '0x03e69f7ce809e81687c69b19a7d7cca45b6d551ffdec73d9bb87178476de1abf' },
  '1.4.1': { address: getAddress('0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99'), codeHash: '0x7c6007a5d711cea8dfd5d91f5940ec29c7f200fe511eb1fc1397b367af3c42f9' },
  '1.5.0': { address: getAddress('0x3EfCBb83A4A7AfcB4F68D501E2c2203a38be77f4'), codeHash: '0x3c6a85bcf7b563daa624b884b4e9a1b9fa5371edde7be945d998071a48f28bbc' },
}

/** The release whose default handler is at `a`, if one is. */
export const handlerRelease = (a: Address): string | undefined => Object.keys(DEFAULT_HANDLER).find((v) => isAddressEqual(DEFAULT_HANDLER[v].address, a))

export const SENTINEL: Address = '0x0000000000000000000000000000000000000001'
/** Modules read at once: more than this many is said, not listed. */
export const MODULES_PAGE = 10

export const MODULES_ABI = parseAbi(['function getModulesPaginated(address start, uint256 pageSize) view returns (address[] array, address next)'])

export interface SafeSettings {
  /** keccak256 of its runtime code, its proxy's, and the singleton the proxy keeps in slot 0 */
  codeHash: Hex
  singleton: Address | null
  modules: Address[]
  /** more modules than one page holds */
  moreModules: boolean
  guard: Address | null
  moduleGuard: Address | null
  fallbackHandler: Address | null
}

/** The address in a storage word, or null for zero. */
export function slotAddress(word: Hex | undefined): Address | null {
  if (!word || BigInt(word) === 0n) return null
  return getAddress(`0x${word.slice(-40)}`)
}

/** Reads the settings; a Safe that isn't on the chain yet has none to read (null). */
export async function readSafeSettings(ctx: Ctx, safe: Address): Promise<SafeSettings | null> {
  const code = await ctx.client.getCode({ address: safe })
  if (!code || code === '0x') return null
  const [singleton, guard, handler, moduleGuard, page] = await Promise.all([
    ctx.client.getStorageAt({ address: safe, slot: '0x0' }),
    ctx.client.getStorageAt({ address: safe, slot: SLOTS.guard }),
    ctx.client.getStorageAt({ address: safe, slot: SLOTS.fallbackHandler }),
    ctx.client.getStorageAt({ address: safe, slot: SLOTS.moduleGuard }),
    ctx.client.readContract({ address: safe, abi: MODULES_ABI, functionName: 'getModulesPaginated', args: [SENTINEL, BigInt(MODULES_PAGE)] }),
  ])
  const [modules, next] = page
  return {
    codeHash: keccak256(code),
    singleton: slotAddress(singleton),
    modules: modules.map((m) => getAddress(m)),
    moreModules: !isAddressEqual(next, SENTINEL) && !isAddressEqual(next, zeroAddress),
    guard: slotAddress(guard),
    moduleGuard: slotAddress(moduleGuard),
    fallbackHandler: slotAddress(handler),
  }
}

/** The release of Safe's CompatibilityFallbackHandler at `a`, if it is one. */
export const defaultHandler = (a: Address | null): string | undefined => (a ? DEFAULT_HANDLERS[a.toLowerCase()] : undefined)

/** Whether every setting is the default. */
export const allDefault = (s: SafeSettings): boolean => s.modules.length === 0 && !s.moreModules && !s.guard && !s.moduleGuard && !!defaultHandler(s.fallbackHandler)

/** The kinds of setting that aren't the default, in the order screens/guards.tsx lists them: a
 * module, a guard, a module guard, no fallback handler, or a handler that isn't one of Safe's
 * CompatibilityFallbackHandlers. */
export type SettingKind = 'module' | 'guard' | 'module-guard' | 'handler' | 'no-handler'

export function settingKinds(s: Pick<SafeSettings, 'modules' | 'guard' | 'moduleGuard' | 'fallbackHandler'>): SettingKind[] {
  const k: SettingKind[] = []
  if (s.modules.length) k.push('module')
  if (s.guard) k.push('guard')
  if (s.moduleGuard) k.push('module-guard')
  if (!s.fallbackHandler) k.push('no-handler')
  else if (!defaultHandler(s.fallbackHandler)) k.push('handler')
  return k
}

/** Why the wallet doesn't sign for a Safe, the first that applies: `version`, it isn't Safe's
 * v1.4.1 L2 singleton behind Safe's v1.4.1 proxy, the only version it signs for; then a setting that
 * isn't the default (SettingKind); then `handler-version`, Safe's own CompatibilityFallbackHandler
 * of another release (1.3.0 or 1.5.0), where the wallet signs with v1.4.1's alone. */
export type SetupRefusal = 'version' | SettingKind | 'handler-version'

/** Why the wallet doesn't sign for a Safe with the settings `s`, its version aside; null where it
 * does. */
export function settingRefusal(s: Omit<SafeSettings, 'codeHash' | 'singleton'>): Exclude<SetupRefusal, 'version'> | null {
  const [kind] = settingKinds(s)
  if (kind || s.moreModules) return kind ?? 'module'
  return isAddressEqual(s.fallbackHandler!, SAFE_141.fallbackHandler) ? null : 'handler-version'
}

/** Why the wallet doesn't sign for a Safe with the settings `s` (SetupRefusal); null where it does.
 * `proxy`: keccak256 of the proxy's runtime code it signs for, Safe's v1.4.1 release's where the
 * build pins no other (flat-owner.ts pins a local build's own). */
export function setupRefusal(s: SafeSettings, proxy: Hex = SAFE_141_CODE.SafeProxy): SetupRefusal | null {
  if (s.codeHash !== proxy || !s.singleton || !isAddressEqual(s.singleton, SAFE_141.singletonL2)) return 'version'
  return settingRefusal(s)
}
