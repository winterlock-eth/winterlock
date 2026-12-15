import FlatV.InitMember
import FlatV.ResetOpening
import Flat.Agile.Lifetime

/-! Composition for a selected sequence of successful calls. The ghost
tables give the plan hashes and prefix digests of that sequence. -/
namespace Blanc.Lift.FlatSafeOwner.Journal
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.Init.Member (Installed frame bootstrapLink)
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b d : Devm} {c : Codec} {m t : Agile.State} {e : Agile.Env}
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

theorem initial {msg : Msg} {post : Devm} {p : Profile} {pk : Nat}
    (h : Installed msg post p pk reads)
    (plan : plans 1 = Init.planWord (firstPlan (profileHash p) pk))
    (head : (heads (bootstrapLink (frame msg) p pk).child).val = Init.digest p pk) :
    let a := firstPlan (profileHash p) pk
    Invariant (frame msg) a reads (words (frame msg) post) (Init.codec (frame msg) p pk)
      (Agile.initial a) plans heads [bootstrapLink (frame msg) p pk] := by
  obtain ⟨history,linked⟩ := h.journal plan head
  exact ⟨h.initial,history,linked,plan,fun _ _ _ _ => rfl⟩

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

theorem retire_linked (h : Invariant s first reads w c m plans heads j) {g : Local.Group}
    (step : Agile.step e (domain s) m (.edit m.ledger.current.base.era
      ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t) :
    Edit.Linked s c t plans heads j := by
  have era := (Reconcile.edit_ok (Agile.core_edit step)).2.1
  have applied := (Agile.local_step step).2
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
