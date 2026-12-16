import FlatV.ResetGrant
import FlatV.ResetRepresentation

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- The interpretation obligations of one reset call, for a model state `m`, codec `c`,
oracle `e` and lookup set `reads`, with `u` the state the acceptance check ran on: the
layout, genesis and head codec laws, the representation of the pre-state, separation of the
written words and blank new-era heads, the frame of every lookup, coverage of the issuer and
the plan's scheme, the profile environments of both checked keys, reachability, and both
verifier interpretations. -/
structure Context (s : Sevm) (b u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  genesisHead : GenesisHead c
  heads : HeadCodec s c
  pre : Rep c reads (words s b) m
  sep : Separated s
  blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0
  frames : ∀ r v, reads r v → Frame s b c r v
  source : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)
  target : reads (actor s) (scheme (plan s).key)
  envRelease : ReleaseEnvironment s b c e.votes
  envAccept : AcceptEnvironment s u c e.votes
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    ReleaseSound s b c m e k g ∧ AcceptSound s u c m e g

/-- `Context` for a codec with edit's history heads (`c.head = Edit.historyHead`, as
`Edit.Context.head`): the genesis head and the heads after a reset come from the history
codec (`genesisHead_of_history`, `heads_of_history`) instead of being assumed. -/
structure HistoryContext (s : Sevm) (b u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  head : c.head = Edit.historyHead
  pre : Rep c reads (words s b) m
  sep : Separated s
  blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0
  frames : ∀ r v, reads r v → Frame s b c r v
  source : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)
  target : reads (actor s) (scheme (plan s).key)
  envRelease : ReleaseEnvironment s b c e.votes
  envAccept : AcceptEnvironment s u c e.votes
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    ReleaseSound s b c m e k g ∧ AcceptSound s u c m e g

theorem HistoryContext.context {u : Devm} (ctx : HistoryContext s b u c m e reads) :
    Context s b u c m e reads :=
  ⟨ctx.hash,ctx.genesis,genesisHead_of_history ctx.head,heads_of_history s ctx.head,ctx.pre,ctx.sep,
    ctx.blank,ctx.frames,ctx.source,ctx.target,ctx.envRelease,ctx.envAccept,ctx.history,ctx.sound⟩

/-- A successful reset at PC 0 of the pinned runtime is the deadline model's reset step at
the block's time: two signatures on the same consent under distinct roles, each with its own
deadline, move to the fresh book, which the post-state represents under the codec with the
new plan hash and the successor's stamp, and the successor manages it. `u` is the state the
acceptance check ran on (the entry's storage, every nonempty code kept). -/
theorem reset_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) :
    Authorized s b ∧ ∃ u : Devm, Observed b u ∧
    ∀ (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    Context s b u c m e reads →
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m) (heir s) = some (next s m) ∧
      Rep (nextCodec s b c) reads (words s d) (next s m) ∧
      Agile.manager (oracle e s m) (next s m) (heir s) = true := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  obtain ⟨x⟩ := acceptance auth
  refine ⟨auth,x.row,⟨x.stor,x.code⟩,?_⟩
  intro c m e reads ctx
  obtain ⟨k,g,found,sign,result,manager⟩ := grant fork auth x ctx.hash ctx.genesis ctx.genesisHead ctx.pre
    ctx.source ctx.target ctx.history data ctx.envRelease ctx.envAccept ctx.sound
  have post := effect auth applied ctx.sep ctx.blank
  refine ⟨k,g,found,sign,result,?_,manager⟩
  intro r v read
  exact preserve_reset ctx.hash ctx.heads auth post (ctx.pre r v read) (ctx.frames r v read)

end Blanc.Lift.FlatSafeOwner.Reset
