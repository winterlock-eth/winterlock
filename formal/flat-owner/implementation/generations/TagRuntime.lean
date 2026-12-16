import FlatV.TagFuture
import FlatV.TraceMember

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d u : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {first : Reconcile.Plan}

/-- The remaining per-read reset obligations are names and addresses.
Old row and profile bounds and fresh head contents follow from history. -/
structure Reset.Layout (s : Sevm) (r : Agile.Row) (v : Scheme) : Prop where
  named : Agile.ident v = cdw s 100 → v = .reusable (cdw s 100)
  row : r ≠ Reset.heir s → Reset.Untouched s (mapSlot (rowId r) 3 + 3)
  rest : r.group ≠ (Reset.heir s).group → ∀ i, i < 2 →
    Reset.Untouched s (headSlot (cdw s 36) r.group + i)
  admission : Agile.ident v ≠ cdw s 100 → Reset.Untouched s (mapSlot (Agile.ident v) 5)
  profile : Agile.ident v = cdw s 100 → Reset.Untouched s (mapSlot (cdw s 100) 4 + 5)

/-- The reset context's fields that history does not supply: the codec laws, the represented
pre-state, coverage, the profile environments, reachability and the verifier interpretations.
The codec uses edit's history heads (`head`, as `Reset.HistoryContext`): the genesis head and the
heads after a reset follow from them (`Reset.genesisHead_of_history`, `Reset.heads_of_history`). -/
structure Reset.Checks (s : Sevm) (b u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  head : c.head = Edit.historyHead
  pre : Rep c reads (words s b) m
  source : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)
  target : reads (actor s) (scheme (Reset.plan s).key)
  envRelease : Reset.ReleaseEnvironment s b c e.votes
  envAccept : Reset.AcceptEnvironment s u c e.votes
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Reset.ReleaseSound s b c m e k g ∧ Reset.AcceptSound s u c m e g

theorem Reset.context_of_history (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Reset.selector)
    (run : Exec 0 s b (.ok d)) (checks : Reset.Checks s b u c m e reads)
    (sep : Reset.Separated s) (tags : Watched reads (words s b)) (unused : Future heads (words s b))
    (root : heads (cdw s 36) (Reset.heir s).group)
    (layout : ∀ r v, reads r v → heads (cdw s 36) r.group ∧ Reset.Layout s r v) :
    Reset.Context s b u c m e reads := by
  have auth := (Reset.reset image fresh fork sel run).1
  have later : eraOf (words s b) < cdw s 36 := by
    rw [eraOf_words]
    exact auth.guarded.step.1
  refine ⟨checks.hash,checks.genesis,Reset.genesisHead_of_history checks.head,
    Reset.heads_of_history s checks.head,checks.pre,sep,?_,?_,checks.source,
    checks.target,checks.envRelease,checks.envAccept,checks.history,checks.sound⟩
  · intro i hi
    have z := unused _ _ root later i hi
    rw [Reset.heir_group auth] at z
    exact z
  intro r v read
  obtain ⟨pair,a⟩ := layout r v read
  have h := tags r v read c checks.hash
  exact ⟨a.named,a.row,fun _ => h.row,a.rest,fun _ => unused _ _ pair later,a.admission,h.admission,a.profile⟩

structure Reach (s : Sevm) (b : Devm) (first : Reconcile.Plan)
    (reads : Agile.Row → Scheme → Prop) (heads : Nat → Nat → Prop) (c : Codec) (m : Agile.State) : Prop where
  signed : Signed.Tracked s b first reads c m
  tags : Watched reads (words s b)
  unused : Future heads (words s b)

open _root_.Blanc.Lift.Init.Member (Installed frame codec keyOf)

/-- The installed member starts all three histories: the signed history at the genesis plan,
the row and admission bounds, and blank heads in every later era. -/
theorem Reach.initial {msg : Msg} {post : Devm} {pk : Nat}
    (init : Installed msg post pk) (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0)
    (away : ∀ r q, reads r q → _root_.Blanc.Lift.Init.Member.Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId)
    (sep : Away heads 1 (fun j => j % 2^256 ≠ 0)) :
    Reach (frame msg) post (firstPlan genesisId (keyOf pk)) reads heads (codec (frame msg) pk Edit.historyHead)
      (Agile.initial (firstPlan genesisId (keyOf pk))) :=
  ⟨Signed.initial init started away named,
    Watched.initial (pk := pk) (head := Edit.historyHead) init.stored started
      (fun g => Edit.historyHead_empty g 0) away,
    Future.initial init.stored sep⟩

theorem Reach.advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (before : Reach s b first reads heads c m)
    (checks : All.Invariant (domain s) first reads (words s b) c m → Watched reads (words s b) →
      Future heads (words s b) → All.Conditions s b d c m e reads)
    (pins : Signed.Management s b c m) (layout : FutureLayout s b heads) :
    All.Result s b d c m e reads ∧ ∃ c' t, Reach s d first reads heads c' t := by
  have ctx := checks before.signed.invariant before.tags before.unused
  obtain ⟨result,tags,c',t,after⟩ := Watched.advance image fresh fork data run before.signed before.tags
    (fun _ _ => ctx) pins
  exact ⟨result,c',t,after,tags,before.unused.post image fresh fork data run ctx layout result⟩

end Blanc.Lift.FlatSafeOwner
