// Read-only transaction review, gated on a locally recomputed SafeTx hash.
import { useEffect, useState } from 'preact/hooks'
import { type Address } from 'viem'
import { short } from '../lib/chain'
import { useApp } from '../app'
import type { Hex } from '../lib/db'
import { type Collected, collect, listingHash, safeTxHash } from '../lib/flows'
import { type Away, queuesFor, transaction } from '../lib/queues'
import { signatureView } from '../lib/queue-view'
import { allowedTokensOf, decode, fromService, tokensOf } from '../lib/safe'
import { suppliesIn } from '../lib/approvals'
import type { ServiceTx } from '../lib/service'
import { ListWarning, useListHits } from './warning-lists'
import { targetsOf } from '../lib/warning-lists'
import { Screen } from '../ui'
import { ReadableBlock, useReadable } from './readable'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, TxDetails, useSafeService, useTokens } from './safe-shared'

/** `home`: the network of the account's Home it was opened from, where that is another (an Activity
 * row on another network, #195): its back step goes there. */
export function TxScreen(props: { chain: number; safe: Address; hash: Hex; home?: number }) {
  const app = useApp()
  const account = app.safeAccount!
  const [rec, setRec] = useState<ServiceTx | null>(null)
  const [away, setAway] = useState<Away[]>([])
  const [hashOk, setHashOk] = useState<boolean | null>(null)
  const [col, setCol] = useState<Collected | null>(null)
  const [loadError, setLoadError] = useState<string | null>(null)
  const { tokens, want } = useTokens(props.chain)

  useEffect(() => {
    ;(async () => {
      try {
        const got = await transaction(await queuesFor(app.env.db, props.chain), props.hash, listingHash(app.env.core, props.chain, props.safe))
        const r = got.value
        setRec(r)
        setAway(got.away)
        if (r.dataDropped) return
        const t = fromService(r)
        const valid = (await safeTxHash(app.env.core, props.chain, props.safe, t)).toLowerCase() === props.hash.toLowerCase()
        setHashOk(valid)
        if (!valid) return
        // the tokens it moves and its gas token, in one read; the supplies of those it allows (#89)
        const d = decode(t, props.safe).decoded
        want([...tokensOf(d), ...(t.gasPrice > 0n && BigInt(t.gasToken) ? [t.gasToken] : [])], allowedTokensOf(d))
        setCol(await collect(app.env, props.chain, props.safe, props.hash, r))
      } catch (e) {
        setLoadError(short(e))
      }
    })()
  }, [props.chain, props.safe, props.hash])
  // the tokens' supplies, where read: an allowance unlimited in practice is warned of (#89)
  const t = rec && !rec.dataDropped ? fromService(rec) : null
  const decoding = t ? decode(t, props.safe, false, suppliesIn(tokens)) : null
  // what the descriptions and selector lists say of its raw calls, read once: each with its call,
  // and a description or a guess wins over "can't say" (#76, #78)
  const reads = useReadable(props.chain, props.safe, hashOk === true && t ? t : undefined)
  const service = useSafeService(props.chain)
  const listed = useListHits(null, hashOk && decoding ? targetsOf(decoding.decoded) : [])
  const views = col ? col.checked.map((x) => signatureView(x, col.owners, account.owner)) : null

  return (
    <Screen title="Transaction" back={`/safe/${props.home ?? props.chain}/${props.safe}`}>
      <code>{props.hash}</code>
      {loadError && <p class="error">{loadError}</p>}
      {rec?.dataDropped && <p class="error">Missing transaction data.</p>}
      {hashOk === false && <p class="error">The transaction does not match its hash.</p>}
      {hashOk && decoding && t && rec && (
        <>
          <FieldsDiffer other={rec.otherFields} panel />
          <Describe d={decoding.decoded} tokens={tokens} safe={props.safe} reads={reads} warnings lead />
          <ReadableBlock reads={reads} />
          <ListWarning hits={listed.hits ?? []} onAllowed={listed.refresh} />
          <TxDetails nonce={t.nonce} />
          <NotAtService held={rec.held ?? []} signatures={views ?? []} service={service} />
        </>
      )}
      <QueuesAway away={away} shared={(col?.threshold ?? 1) > 1} />
      {hashOk && col && <p>{col.sigs.length} verified signatures. {col.threshold} required.</p>}
      {hashOk && views?.map((v, i) => <p key={i}><code>{v.shown}</code> · {v.verdict}{v.forged && ' · Invalid signature attributed to an owner'}</p>)}
    </Screen>
  )
}
