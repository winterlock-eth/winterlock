// A connection lasts for one top-level page and one open flat wallet. Only
// account discovery and guarded Safe messages are offered on this local route.
import { type Hex, getTypesForEIP712Domain, toHex } from 'viem'
import { checkTypedAccounts, personalBytes, personalMessage, typedMessage } from './dapp-message'
import { type DappListener, broadcast } from './dapp-port'
import { CODE, RpcFail, USER_REJECTED, printable } from './dapp-rpc'
import {
  type Env, type FlatAccount, type Local, FLAT_VAULT_LOCK, flatMessage, readFlat, requireReviewedAccount,
} from './flat-owner'
import { LIMIT_EXCEEDED, noteRejected, quietRefusal } from './quiet'
import { assertUnlocked } from './sealed'

type Message = {
  method: 'personal_sign' | 'eth_signTypedData_v4'
  hash: Hex
  body: string
  permit: boolean
}

export interface FlatAsk {
  id: number
  origin: string
  chain: number
  message?: Message
  approve(): Promise<void>
  reject(): void
}

const rejected = () => new RpcFail(CODE.rejected, USER_REJECTED)
const closed = () => new RpcFail(4900, 'The local wallet is no longer connected.')

/** Use the same decoder as the side panel. Never display a truncated
 * message, sign a bare hash, or accept a typed request for another network. */
export function flatSiteMessage(wallet: FlatAccount, chain: number, method: string, params: unknown): Message {
  if (method !== 'personal_sign' && method !== 'eth_signTypedData_v4')
    throw new RpcFail(CODE.unsupported, 'The local wallet supports only personal_sign and eth_signTypedData_v4.')
  if (!Array.isArray(params) || params.length !== 2)
    throw new RpcFail(CODE.params, 'Expected one message and the connected Safe.')
  if (method === 'personal_sign') {
    const { hash, view } = personalMessage(params, wallet.safe)
    const bytes = personalBytes(params, wallet.safe)
    if (!bytes.length || bytes.length === 32 || bytes.length > 2000)
      throw new RpcFail(CODE.params, 'Use a nonempty message of up to 2000 bytes. The local wallet refuses 32-byte hashes.')
    return { method, hash, body: view.text ?? view.hex!, permit: false }
  }
  const { hash, view } = typedMessage(params, wallet.safe, chain)
  const data = view.typed!.data!
  if (data.domain.chainId == null) throw new RpcFail(CODE.params, 'The local wallet requires a chainId in the typed domain.')
  // viem uses an explicit EIP712Domain if supplied. With an inferred
  // domain a string-valued chainId can be omitted from the signed hash.
  const fields = data.types.EIP712Domain ?? getTypesForEIP712Domain({ domain: data.domain })
  const chainFields = fields.filter(f => f.name === 'chainId')
  if (chainFields.length !== 1 || chainFields[0].type !== 'uint256' || data.primaryType === 'EIP712Domain')
    throw new RpcFail(CODE.params, 'The signed domain must include the local chainId as uint256.')
  const check = checkTypedAccounts({ wallet: true, accounts: [[wallet.safe, 'site'], [wallet.owner, 'owner']] }, data)
  if (check?.privately) throw rejected()
  if (check?.refused) throw new RpcFail(CODE.params, check.told ?? check.refused)
  const raw = JSON.stringify(data, null, 2)
  if (raw.length > 8000) throw new RpcFail(CODE.params, 'The typed request is too large to review.')
  return { method, hash, body: raw.split('\n').map(line => printable(line, 8001)).join('\n'), permit: !!view.typed?.permit }
}

export function flatDapps(env: Env, local: Local, wallet: FlatAccount, show: (ask?: FlatAsk) => void): DappListener {
  if (![31337, 31338].includes(local.chain) || wallet.cosigner) throw new Error('Expected a local single-owner Safe.')
  const connections = new Map<number, string>()
  let next = 0
  let pending: { tab: number; cancel(error: RpcFail): void } | undefined
  let stopped = false

  return {
    async answer(origin, tab, method, params) {
      if (stopped) throw closed()
      assertUnlocked(env.db)
      if (method === 'eth_chainId') return toHex(local.chain)
      if (method === 'net_version') return String(local.chain)
      const connected = connections.get(tab) === origin
      if (method === 'eth_accounts' || (method === 'eth_requestAccounts' && connected))
        return connected ? [wallet.safe] : []
      if (!connected && method !== 'eth_requestAccounts') throw new RpcFail(4100, 'Connect this page first.')
      const quiet = quietRefusal(origin, 0)
      if (quiet) throw quiet
      if (pending) throw new RpcFail(LIMIT_EXCEEDED, 'Another request is waiting for review.')
      const message = connected ? flatSiteMessage(wallet, local.chain, method, params) : undefined
      return new Promise((resolve, reject) => {
        let started = false
        const current = {
          tab,
          cancel(error: RpcFail) {
            if (pending !== current) return
            pending = undefined
            show()
            reject(error)
          },
        }
        pending = current
        show({
          id: ++next, origin, chain: local.chain, message,
          reject() {
            if (started || pending !== current) return
            noteRejected(origin)
            current.cancel(rejected())
          },
          async approve() {
            if (started || pending !== current) return
            started = true
            try {
              const result = await navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
                if (pending !== current) throw closed()
                if (message) return flatMessage(env, local, message.hash, wallet)
                requireReviewedAccount(wallet, await readFlat(env, local))
                return [wallet.safe]
              })
              if (pending !== current) return
              assertUnlocked(env.db)
              if (!message) connections.set(tab, origin)
              pending = undefined
              show()
              resolve(result)
              if (!message) broadcast()
            } catch (e) {
              if (pending === current && connections.delete(tab)) broadcast()
              current.cancel(closed())
              throw e
            }
          },
        })
      })
    },
    error(e) {
      // The page may hear parameter errors, never details of a stored key or RPC failure.
      return e instanceof RpcFail ? { code: e.code, message: e.message } : { code: 4900, message: closed().message }
    },
    dropTab(tab) {
      connections.delete(tab)
      if (pending?.tab === tab) pending.cancel(closed())
    },
    close() {
      stopped = true
      connections.clear()
      pending?.cancel(closed())
    },
  }
}
