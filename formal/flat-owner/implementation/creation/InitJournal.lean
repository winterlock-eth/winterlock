import FlatV.InitInvariant
import FlatV.InitOpening
import FlatV.ResetOpening
import FlatV.EditOpening

/-! Composition for a selected sequence of successful calls. The ghost
tables give the plan hashes and prefix digests of that sequence. -/
namespace Blanc.Lift.FlatSafeOwner.Journal
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.Init.Member (Installed frame bootstrapLink codec keyOf Away)
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b d : Devm} {c : Codec} {m t : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {plans : Nat → Nat} {heads : Stamp.Heads}
  {j : External.Journal} {first : Reconcile.Plan} {w : Flat.Storage.Words}

/-- Stamp codecs constructed by creation, edit and reset ignore the ledger
argument. In particular retiring one group cannot alter another's stamps. -/
structure Invariant (s : Sevm) (first : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (w : Flat.Storage.Words) (c : Codec) (m : Agile.State)
    (plans : Nat → Nat) (heads : Stamp.Heads) (j : External.Journal) : Prop where
  model : All.Invariant (domain s) first reads w c m
  history : External.History (domain s) first m j
  linked : Edit.Linked s c m plans heads j
  current : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era
  stable : ∀ x y r g, c.stamp x r g = c.stamp y r g

/-- The created member starts the journal: its storage represents the initial book
(`Installed.initial`) and the one-link journal of the genesis registration agrees with
its stamp. -/
theorem initial {msg : Msg} {post : Devm} {pk : Nat}
    (h : Installed msg post pk) (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0)
    (away : ∀ r q, reads r q → Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId)
    (plan : plans 1 = _root_.Blanc.Lift.Init.Member.planWord 1 0 lsfId pk)
    (head : (heads (bootstrapLink (frame msg) pk).child).val = _root_.Blanc.Lift.Init.Member.headWord pk) :
    let a := firstPlan genesisId (keyOf pk)
    Invariant (frame msg) a reads (sto post msg.currentTarget) (codec (frame msg) pk Edit.historyHead)
      (Agile.initial a) plans heads [bootstrapLink (frame msg) pk] := by
  obtain ⟨history,linked⟩ := h.journal (head := Edit.historyHead) plan head
  refine ⟨h.initial started away named,history,linked,?_,fun _ _ _ _ => rfl⟩
  have mp : _root_.Blanc.Lift.Init.Member.planWord 1 0 lsfId pk =
      _root_.Blanc.Lift.Init.Member.planWord 1 0 lsfId (keyOf pk) := by
    rw [← Init.Member.member_plan (s := frame msg) (pk := pk)]
    rfl
  show plans 1 = (codec (frame msg) pk Edit.historyHead).plan (firstPlan genesisId (keyOf pk))
  rw [plan, mp]
  simp only [codec, firstPlan, rowId, genesisId, Nat.zero_mul, Nat.add_zero]

/-- Move to another call frame on the same member and chain. Calldata,
caller and gas may change. The represented words are a separate parameter. -/
theorem Invariant.frame {u : Sevm} (h : Invariant s first reads w c m plans heads j)
    (same : domain u = domain s) : Invariant u first reads w c m plans heads j := by
  have mix : Edit.mix u plans = Edit.mix s plans := by
    have chain : chainOf u = chainOf s := congrArg Agile.Domain.chain same
    have owner : ownerOf u = ownerOf s := congrArg Agile.Domain.owner same
    funext prior item
    simp only [Edit.mix,domainWord,chain,owner]
  refine ⟨by rw [same]; exact h.model,by rw [same]; exact h.history,?_,h.current,h.stable⟩
  unfold Edit.Linked Edit.refAt
  rw [mix,same]
  exact h.linked

/-- Group retirement keeps every live stamp and the era. -/
theorem retire_linked (h : Invariant s first reads w c m plans heads j) {g : Local.Group} {now : Nat}
    (step : Deadline.step e (domain s) now m (action s m g) (witness s) = some t) :
    Edit.Linked s c t plans heads j := by
  have ok := (Deadline.lands step).2
  have era := (Reconcile.edit_ok (Agile.core_edit ok)).2.1
  have applied := (Agile.local_step ok).2
  intro r k stamp found
  unfold Agile.row at found
  by_cases hit : r.group = cdw s 36
  · rw [hit] at found
    have retired := Local.written applied
    simp only [request,Local.result] at retired
    rw [retired] at found
    contradiction
  rw [Local.unchanged applied hit] at found
  rw [h.stable t.ledger m.ledger]
  unfold Edit.refAt
  rw [era]
  exact h.linked r k stamp found

end Blanc.Lift.FlatSafeOwner.Journal
