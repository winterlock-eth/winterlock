// What can take a Safe over (lib/takeover.ts), refused before a key signs: a call to the Safe
// itself (but a cancel, and from the queue a change of owners or a setting put back, which
// safe-undo.test.ts covers), a delegatecall to anything but
// MultiSendCallOnly v1.4.1 with its code checked and its calls under the same rule, and a gas refund.
// A shared Safe's vote in the wallet (team-send.ts, teamSelfCall) signs no call to the Safe itself
// but a cancel: no change of signers or threshold, nor a setting put back.
import { type Address, type Hex, encodeFunctionData, parseAbi, zeroAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import type { Ctx } from '../src/lib/chain'
import { CODE, RpcFail, plan } from '../src/lib/dapp'
import { Refused } from '../src/lib/keylog'
import { ownerChangeData } from '../src/lib/owner-calls'
import type { RelayerTerms } from '../src/lib/relayer'
import { ERC20_ABI, MULTISEND, type SafeTx, batchTx, cancelTx, safeTx } from '../src/lib/safe'
import { SELF_RULE, SIGNED_SELF_CALLS, refundTerms, refuseTakeover, selfCallRefusal, selfCallWords, splitRule, takeoverRefusal } from '../src/lib/takeover'
import { TEAM_TEXTS, teamSelfCall } from '../src/lib/team-send'
import { ChainStandIn, MULTISEND_CODE } from './chain-stand-in'

const SAFE = '0x7e3ad4Cd7d0f546c22aA19635066cfA859fD12c1' as Address
const OWNER = '0x4896d2dA92365388A0f9FA553c23dD50361d986a' as Address
const OTHER = '0x1FD721fE2C564fFcf6Ef60ac7514fca1FeA056A2' as Address
const FEE = '0x00000000000000000000000000000000000Fee01' as Address
const USDC = '0x1c7D4B196Cb0C7B01d743Fbc6116a902379C7238' as Address
const STRANGER = '0x5555555555555555555555555555555555555555' as Address

const SELF = parseAbi([
  'function enableModule(address module)',
  'function setGuard(address guard)',
  'function setFallbackHandler(address handler)',
  'function setModuleGuard(address moduleGuard)',
  'function setup(address[] owners, uint256 threshold, address to, bytes data, address fallbackHandler, address paymentToken, uint256 payment, address paymentReceiver)',
])
const enableModule = encodeFunctionData({ abi: SELF, functionName: 'enableModule', args: [STRANGER] })
const setGuard = encodeFunctionData({ abi: SELF, functionName: 'setGuard', args: [STRANGER] })
const setHandler = encodeFunctionData({ abi: SELF, functionName: 'setFallbackHandler', args: [STRANGER] })
const setup = encodeFunctionData({ abi: SELF, functionName: 'setup', args: [[STRANGER], 1n, zeroAddress, '0x', zeroAddress, zeroAddress, 0n, zeroAddress] })
const addOwner = ownerChangeData([OWNER], { kind: 'add', owner: STRANGER, threshold: 1 })
const transfer = encodeFunctionData({ abi: ERC20_ABI, functionName: 'transfer', args: [OTHER, 5n] })

const TERMS = refundTerms({ chains: [{ chainId: 11155111, name: 'Sepolia', currencies: { ETH: null, USDC } }], feeAccount: FEE, feeUsd: '0', usdDecimals: 6 } as RelayerTerms, 11155111)
const tx = (f: Partial<SafeTx>) => safeTx({ to: OTHER, nonce: 3n, ...f })

describe('a call to the Safe itself', () => {
  it('names what it calls; a cancel passes, and a change of signers where it may', () => {
    expect(selfCallRefusal({ to: OTHER, value: 0n, data: enableModule }, SAFE, false)).toBeNull()
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: '0x' }, SAFE, false)).toBeNull()
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: enableModule }, SAFE, true)).toBe('enableModule')
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: encodeFunctionData({ abi: SELF, functionName: 'setModuleGuard', args: [STRANGER] }) }, SAFE, true)).toBe('setModuleGuard')
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: addOwner }, SAFE, true)).toBeNull()
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: addOwner }, SAFE, false)).toBe('addOwnerWithThreshold')
    expect(selfCallRefusal({ to: SAFE, value: 1n, data: addOwner }, SAFE, true)).toBe('addOwnerWithThreshold')
    expect(selfCallRefusal({ to: SAFE, value: 1n, data: '0x' }, SAFE, true)).toBe('with ETH and no data')
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: '0x010203' }, SAFE, true)).toBe('with data too short to name a function')
    expect(selfCallRefusal({ to: SAFE, value: 0n, data: '0x12345678' }, SAFE, true)).toBe('function 0x12345678')
  })

  it('from a dapp: refused, signer changes included; a cancel passes', () => {
    for (const data of [enableModule, setGuard, setHandler, setup, addOwner]) {
      const r = takeoverRefusal(tx({ to: SAFE, data }), SAFE, 'dapp', null)
      expect(r?.rule).toBe('self')
      expect(r?.text).toMatch(/Signers screen/)
    }
    expect(takeoverRefusal(cancelTx(SAFE, 3n), SAFE, 'dapp', null)).toBeNull()
    expect(takeoverRefusal(tx({ data: transfer, to: USDC }), SAFE, 'dapp', null)).toBeNull()
  })

  it('from the queue: modules, guard, fallback handler and setup refused; a change of signers or threshold passes', () => {
    for (const data of [enableModule, setGuard, setHandler, setup, '0xdeadbeef' as Hex]) expect(takeoverRefusal(tx({ to: SAFE, data }), SAFE, 'queue', null)?.rule).toBe('self')
    expect(takeoverRefusal(tx({ to: SAFE, data: enableModule }), SAFE, 'queue', null)?.text).toBe(
      'It calls the Safe itself (enableModule). A call to the Safe itself can enable a module, set a guard or a fallback handler, or add a signer. Of the calls a Safe makes to itself, Winterlock signs only these: a cancel (an empty transaction that takes another one’s nonce, so that one can’t execute), a change of signers or threshold, removing a module, a guard or a module guard, and putting back Safe’s default fallback handler. In a batch it signs no change of signers or threshold, and for a site or dapp only a cancel.',
    )
    for (const data of [addOwner, ownerChangeData([OWNER, STRANGER], { kind: 'remove', owner: STRANGER, threshold: 1 }), ownerChangeData([OWNER], { kind: 'threshold', threshold: 1 })]) {
      expect(takeoverRefusal(tx({ to: SAFE, data }), SAFE, 'queue', null)).toBeNull()
    }
    expect(takeoverRefusal(cancelTx(SAFE, 3n), SAFE, 'queue', null)).toBeNull()
  })
})

describe('a shared Safe’s vote in the wallet', () => {
  const UNDO = parseAbi(['function disableModule(address prevModule, address module)'])
  it('refuses every call to the Safe itself, signer changes and settings put back included, alone or in a batch; a cancel and a transfer pass', () => {
    const calls: [Hex, string][] = [
      [addOwner, 'addOwnerWithThreshold'],
      [ownerChangeData([OWNER, STRANGER], { kind: 'remove', owner: STRANGER, threshold: 1 }), 'removeOwner'],
      [ownerChangeData([OWNER], { kind: 'swap', oldOwner: OWNER, newOwner: STRANGER }), 'swapOwner'],
      [ownerChangeData([OWNER], { kind: 'threshold', threshold: 1 }), 'changeThreshold'],
      [enableModule, 'enableModule'],
      [encodeFunctionData({ abi: UNDO, functionName: 'disableModule', args: ['0x0000000000000000000000000000000000000001', STRANGER] }), 'disableModule'],
      [setGuard, 'setGuard'],
      [encodeFunctionData({ abi: SELF, functionName: 'setGuard', args: [zeroAddress] }), 'setGuard'],
      [encodeFunctionData({ abi: SELF, functionName: 'setModuleGuard', args: [STRANGER] }), 'setModuleGuard'],
      [setHandler, 'setFallbackHandler'],
      [setup, 'setup'],
    ]
    for (const [data, what] of calls) {
      expect(teamSelfCall(tx({ to: SAFE, data }), SAFE)).toBe(TEAM_TEXTS.selfCall(what))
      expect(teamSelfCall(batchTx([{ to: OTHER, value: 1n, data: '0x' }, { to: SAFE, value: 0n, data }], 3n), SAFE)).toBe(TEAM_TEXTS.selfCall(what))
    }
    expect(teamSelfCall(tx({ to: SAFE, value: 1n }), SAFE)).toBe(TEAM_TEXTS.selfCall('with ETH and no data'))
    expect(TEAM_TEXTS.selfCall('addOwnerWithThreshold')).toBe(
      'Winterlock doesn’t sign this. It calls the Safe itself (addOwnerWithThreshold). A call to the Safe itself can enable a module, set a guard or a fallback handler, or add a signer. The wallet signs no such call for a shared Safe, only a cancel.',
    )
    expect(teamSelfCall(cancelTx(SAFE, 3n), SAFE)).toBeNull()
    expect(teamSelfCall(tx({ to: USDC, data: transfer }), SAFE)).toBeNull()
    expect(teamSelfCall(tx({ to: OTHER, value: 1n }), SAFE)).toBeNull()
  })

  it('refuses delegatecalls and batches even without a call to the Safe itself', () => {
    expect(teamSelfCall(tx({ to: OTHER, data: '0x12345678', operation: 1 }), SAFE)).toBe(TEAM_TEXTS.notCall)
    expect(teamSelfCall(tx({ to: SAFE, operation: 1 }), SAFE)).toBe(TEAM_TEXTS.notCall)
    expect(teamSelfCall(tx({ to: MULTISEND.address, data: '0x8d80ff0a', operation: 1 }), SAFE)).toBe(TEAM_TEXTS.notCall)
    expect(teamSelfCall(batchTx([{ to: OTHER, value: 1n, data: '0x' }, { to: USDC, value: 0n, data: transfer }], 3n), SAFE)).toBe(TEAM_TEXTS.notCall)
  })
})

describe('a delegatecall', () => {
  it('only to MultiSendCallOnly, as a batch of calls it can read', () => {
    expect(takeoverRefusal(tx({ to: STRANGER, data: '0x12345678', operation: 1 }), SAFE, 'queue', null)?.rule).toBe('delegatecall')
    expect(takeoverRefusal(tx({ to: SAFE, operation: 1 }), SAFE, 'queue', null)?.rule).toBe('delegatecall')
    // MultiSendCallOnly's address with a payload that isn't a batch of calls
    expect(takeoverRefusal(tx({ to: MULTISEND.address, data: '0x8d80ff0a', operation: 1 }), SAFE, 'queue', null)?.rule).toBe('delegatecall')
    const ok = batchTx([{ to: OTHER, value: 1n, data: '0x' }, { to: USDC, value: 0n, data: transfer }], 3n)
    expect(takeoverRefusal(ok, SAFE, 'dapp', null)).toBeNull()
    expect(takeoverRefusal(ok, SAFE, 'queue', null)).toBeNull()
  })

  it('a batch’s calls under the same rule, with no exception but a cancel', () => {
    const bad = batchTx([{ to: OTHER, value: 1n, data: '0x' }, { to: SAFE, value: 0n, data: setGuard }], 3n)
    const r = takeoverRefusal(bad, SAFE, 'queue', null)
    expect(r?.rule).toBe('batch-self')
    expect(r?.text).toMatch(/^Call 2 of the batch calls the Safe itself \(setGuard to 0x5555555555555555555555555555555555555555\)/)
    // a change of owners inside a batch: refused, from the queue too
    expect(takeoverRefusal(batchTx([{ to: SAFE, value: 0n, data: addOwner }, { to: OTHER, value: 1n, data: '0x' }], 3n), SAFE, 'queue', null)?.rule).toBe('batch-self')
    // a cancel inside a batch passes
    expect(takeoverRefusal(batchTx([{ to: SAFE, value: 0n, data: '0x' }, { to: OTHER, value: 1n, data: '0x' }], 3n), SAFE, 'queue', null)).toBeNull()
  })
})

describe('a gas refund', () => {
  it('none, or to the configured relayer’s fee account in a currency it quotes', () => {
    expect(TERMS).toEqual({ feeAccount: FEE, tokens: [zeroAddress, USDC] })
    // gasPrice 0 pays nothing, whatever the other fields say
    expect(takeoverRefusal(tx({ gasPrice: 0n, refundReceiver: STRANGER, gasToken: STRANGER }), SAFE, 'queue', null)).toBeNull()
    expect(takeoverRefusal(tx({ gasPrice: 5n, safeTxGas: 1n, baseGas: 9n, refundReceiver: FEE }), SAFE, 'queue', TERMS)).toBeNull()
    expect(takeoverRefusal(tx({ gasPrice: 5n, refundReceiver: FEE, gasToken: USDC }), SAFE, 'queue', TERMS)).toBeNull()
    // a cancel with the relayer's refund, as another member's Winterlock proposes it
    expect(takeoverRefusal({ ...cancelTx(SAFE, 3n), gasPrice: 5n, refundReceiver: FEE }, SAFE, 'queue', TERMS)).toBeNull()
  })

  it('anything else is refused, and so is any refund with no relayer to compare', () => {
    expect(takeoverRefusal(tx({ gasPrice: 5n, refundReceiver: STRANGER }), SAFE, 'queue', TERMS)?.text).toBe(
      `Its gas refund pays ${STRANGER}, in ETH. Winterlock signs a refund only to the relayer named in Settings (its fee account ${FEE}), in a currency it quotes, or a transaction with no refund.`,
    )
    expect(takeoverRefusal(tx({ gasPrice: 5n }), SAFE, 'queue', TERMS)?.text).toMatch(/^Its gas refund pays whoever executes it, in ETH/)
    expect(takeoverRefusal(tx({ gasPrice: 5n, refundReceiver: FEE, gasToken: STRANGER }), SAFE, 'queue', TERMS)?.text).toMatch(new RegExp(`in the token ${STRANGER}`))
    expect(takeoverRefusal(tx({ gasPrice: 5n, refundReceiver: FEE }), SAFE, 'queue', null)?.rule).toBe('refund')
    expect(takeoverRefusal({ ...cancelTx(SAFE, 3n), gasPrice: 5n, refundReceiver: STRANGER }, SAFE, 'queue', TERMS)?.rule).toBe('refund')
    // a relayer that quotes in nothing on this chain
    expect(refundTerms({ chains: [], feeAccount: FEE } as unknown as RelayerTerms, 11155111)).toEqual({ feeAccount: FEE, tokens: [] })
  })
})

// Safe v1.4.1's runtime code at the canonical address, from Sourcify (the Python signer's vectors)
const CANONICAL = MULTISEND_CODE

/** A chain whose only read here is MultiSendCallOnly's code, `code`. */
function ctxWith(code: Hex): Ctx {
  const chain = new ChainStandIn()
  chain.setCode(MULTISEND.address, code)
  chain.intercept((method, params) => {
    if (method !== 'eth_getCode') throw new Error(`unexpected ${method}`)
    expect((params as [string])[0].toLowerCase()).toBe(MULTISEND.address.toLowerCase())
    return undefined
  })
  return chain.ctx()
}

describe('the checks with the chain and the relayer', () => {
  const batch = batchTx([{ to: OTHER, value: 1n, data: '0x' }], 3n)
  const terms = { chains: [{ chainId: 11155111, name: 'Sepolia', currencies: { ETH: null } }], feeAccount: FEE, feeUsd: '0', usdDecimals: 6 } as unknown as RelayerTerms

  it('a batch passes only with MultiSendCallOnly v1.4.1’s code at its address', async () => {
    await expect(refuseTakeover(ctxWith(CANONICAL), SAFE, batch, 'dapp')).resolves.toBeUndefined()
    await expect(refuseTakeover(ctxWith('0x6080604052'), SAFE, batch, 'dapp')).rejects.toThrow(/isn’t Safe’s MultiSendCallOnly/)
    await expect(refuseTakeover(ctxWith(CANONICAL), SAFE, tx({ to: STRANGER, operation: 1 }), 'queue')).rejects.toThrow(/^Winterlock doesn’t sign this\. It delegatecalls/)
  })

  it('the relayer’s terms are asked only for a refund; a relayer that doesn’t answer refuses it', async () => {
    const ask = vi.fn(async () => terms)
    await refuseTakeover(ctxWith(CANONICAL), SAFE, tx({}), 'queue', ask)
    expect(ask).not.toHaveBeenCalled()
    await refuseTakeover(ctxWith(CANONICAL), SAFE, tx({ gasPrice: 5n, refundReceiver: FEE }), 'queue', ask)
    expect(ask).toHaveBeenCalledTimes(1)
    await expect(refuseTakeover(ctxWith(CANONICAL), SAFE, tx({ gasPrice: 5n, refundReceiver: STRANGER }), 'queue', ask)).rejects.toThrow(Refused)
    const away = async (): Promise<RelayerTerms> => {
      throw new Error('fetch failed')
    }
    await expect(refuseTakeover(ctxWith(CANONICAL), SAFE, tx({ gasPrice: 5n, refundReceiver: FEE }), 'queue', away)).rejects.toThrow(/doesn’t answer, so the refund can’t be checked/)
  })
})

describe('a dapp’s request', () => {
  const ctx = { chain: 11155111, safe: SAFE, batches: true }
  const fails = (f: () => unknown, re: RegExp) => {
    try {
      f()
    } catch (e) {
      expect(e).toBeInstanceOf(RpcFail)
      expect((e as RpcFail).code).toBe(CODE.rejected)
      expect((e as RpcFail).message).toMatch(re)
      return
    }
    throw new Error('not refused')
  }

  it('a call to the Safe itself is refused at once, alone or in a batch; a cancel isn’t', () => {
    fails(() => plan('eth_sendTransaction', [{ to: SAFE, data: enableModule }], undefined, ctx), /^the transaction calls the Safe itself \(enableModule\)/)
    fails(() => plan('eth_sendTransaction', [{ to: SAFE, value: '0x1' }], undefined, ctx), /calls the Safe itself \(with ETH and no data\)/)
    fails(() => plan('eth_sendTransaction', [{ to: SAFE, data: '0xdeadbeef' }], undefined, ctx), /function 0xdeadbeef/)
    fails(() => plan('wallet_sendCalls', [{ calls: [{ to: OTHER, value: '0x1' }, { to: SAFE, data: setHandler }] }], undefined, ctx), /^call 2 calls the Safe itself \(setFallbackHandler\)/)
    expect(plan('eth_sendTransaction', [{ to: SAFE }], undefined, ctx)).toEqual({ kind: 'tx', method: 'eth_sendTransaction', calls: [{ to: SAFE, value: 0n, data: '0x' }] })
  })
})

describe('a refusal on the screens: its reason first, the rule folded (#91)', () => {
  it('a queue’s call to the Safe itself: the reason, then all of the rule', () => {
    for (const data of [enableModule, setGuard, setHandler]) {
      const text = `Winterlock doesn’t sign this. ${takeoverRefusal(tx({ to: SAFE, data }), SAFE, 'queue', null)!.text}`
      const { reason, rule } = splitRule(text)
      expect(rule).toBe(SELF_RULE)
      expect(rule).toContain(SIGNED_SELF_CALLS)
      expect(reason).toMatch(/^Winterlock doesn’t sign this\. It calls the Safe itself \(.+\)\.( .+)?$/)
      expect(`${reason} ${rule}`).toBe(text)
    }
  })

  it('a refusal without the rule stays whole', () => {
    const text = `Winterlock doesn’t sign this. ${takeoverRefusal(tx({ to: SAFE, data: enableModule }), SAFE, 'dapp', null)!.text}`
    expect(splitRule(text)).toEqual({ reason: text, rule: null })
  })

  it('a site’s call to the Safe itself in words; one without words keeps its name', () => {
    expect(selfCallWords('disableModule')).toBe('to remove a module')
    expect(selfCallWords('setGuard to 0x5555555555555555555555555555555555555555')).toBe('to set a guard')
    expect(selfCallWords('function 0xdeadbeef')).toBeNull()
  })
})
