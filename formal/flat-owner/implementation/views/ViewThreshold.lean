import FlatV.ViewSigner

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {w : Bundle.Session} {initial : Devm} {bs : Bytes} {xs : List Bundle.Part} {caller : Nat}
    {calls : Nat → Call}

/-- Safe's external transaction semantics on this contract-only path.
Each response is a STATICCALL observation, before interpreting the owner. -/
structure Validated (w : Bundle.Session) (initial : Devm) (bs : Bytes) (calls : Nat → Call) : Prop where
  positive : 0 < w.threshold
  checked : ∀ xs, Bundle.safeParts bs (65*w.threshold) w.threshold 0 = some xs →
    (xs.map Bundle.Part.owner).Pairwise (· < ·) ∧
    ∀ x ∈ xs, w.owners.contains x.owner = true ∧ CheckedCall w initial x (calls x.owner)

private theorem collect (rest : Nat → Bundle.Observation)
    {P : Bundle.Part → Bundle.Observation → Prop}
    (ordered : (xs.map Bundle.Part.owner).Pairwise (· < ·))
    (each : ∀ x ∈ xs, ∃ o, P x o) :
    ∃ obs : Nat → Bundle.Observation, ∀ x ∈ xs, P x (obs x.owner) := by
  induction xs with
  | nil => exact ⟨rest,by simp⟩
  | cons x xs ih =>
    rw [List.map_cons,List.pairwise_cons] at ordered
    obtain ⟨o,seen⟩ := each x List.mem_cons_self
    obtain ⟨obs,all⟩ := ih ordered.2 (fun y hy => each y (List.mem_cons_of_mem _ hy))
    refine ⟨fun n => if n = x.owner then o else obs n,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | old
    · simpa only [ite_true] using seen
    have ne := Nat.ne_of_gt (ordered.1 y.owner (List.mem_map_of_mem old))
    simpa only [ite_eq_right ne] using all y old

/-- Construct the session observations that supply all four premises
of Bundle.votes, including the actual magic values returned to Safe. -/
theorem accepted (scan : Scanned w initial bs caller xs) (cap : w.cap ≤ 256)
    (validated : Validated w initial bs calls) :
    ∃ obs, let v := {w with observe := obs}
      Bundle.Accepted v bs ∧ Bundle.Hook v bs caller w.threshold (w.tx.nonce+1) xs ∧
      Bundle.Getters v w.threshold (w.tx.nonce+1) ∧
      ∀ x ∈ xs, Bundle.Stable v (obs x.owner) ∧ Observed w initial x (calls x.owner) (obs x.owner) := by
  have parts := (Bundle.same_parts le_rfl scan.parts).1
  obtain ⟨ordered,checks⟩ := validated.checked xs parts
  obtain ⟨obs,all⟩ := collect (xs:=xs)
    (P:=fun x o => Observed w initial x (calls x.owner) o)
    w.observe ordered (fun x hx => observed scan hx (checks x hx).2)
  let v := {w with observe := obs}
  have accepted : Bundle.Accepted v bs := by
    refine ⟨validated.positive,?_⟩
    intro ys read
    obtain rfl := Option.some.inj (read.symm.trans parts)
    refine ⟨ordered,?_⟩
    intro x hx
    have d := (all x hx).called
    exact ⟨(checks x hx).1,d.target,d.caller,d.input,d.selector,d.run⟩
  obtain ⟨hook,getters⟩ := Bundle.Parsed.finish (w:=v) scan cap (by
    intro x hx before seen
    have o := all x hx
    refine ⟨o.image.trans (seen.unchanged.code _ o.present).symm,?_,?_⟩
    · change ((obs x.owner).rowAt _).stamp ≠ 0
      rw [o.lookup]
      exact seen.active
    change Guard.preview w.allow w.cap ((obs x.owner).rowAt _).profile
      ((obs x.owner).rowAt _).stamp _ = some true
    rw [o.lookup]
    exact seen.approved)
  refine ⟨obs,accepted,hook,getters,?_⟩
  intro x hx
  have o := all x hx
  exact ⟨⟨o.same.binding,o.same.storage,o.same.read⟩,o⟩

theorem countedCalls (scan : Scanned w initial bs caller xs) (cap : w.cap ≤ 256)
    (validated : Validated w initial bs calls) :
    ∃ obs, let v := {w with observe := obs}
      Safe.check (Bundle.rules v) w.tx (xs.map (Bundle.vote v)) = true ∧
      (xs.map Bundle.Part.owner).Nodup ∧ xs.length = w.threshold ∧
      ∀ x ∈ xs, Observed w initial x (calls x.owner) (obs x.owner) ∧
        Bundle.Counted v x (obs x.owner) := by
  obtain ⟨obs,safe,hook,getters,all⟩ := accepted scan cap validated
  obtain ⟨_,_,size,ok,distinct,checked⟩ :=
    Bundle.votes safe hook getters (fun x hx => (all x hx).1)
  exact ⟨obs,ok,distinct,size,fun x hx => ⟨(all x hx).2,checked x hx⟩⟩

end Blanc.Lift.FlatSafeOwner.Views
