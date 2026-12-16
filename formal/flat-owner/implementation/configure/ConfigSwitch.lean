import FlatV.ConfigModel

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d u : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env} {r : Agile.Row}

/-- The status word of `id` in the layout: retirement byte and admitted era. -/
theorem status_reads (hash : c.slot = mapSlot) (x : Devm) (id : Nat) :
    statusRetired.read (statusWords c (words s x) id) = sto x s.currentTarget (mapSlot id 5) / 2^64 % 256 ∧
    statusAdmitted.read (statusWords c (words s x) id) = sto x s.currentTarget (mapSlot id 5) % 2^64 := by
  simp only [statusRetired, statusAdmitted, statusWords, Field.read, hash, status]
  rw [atOffset, Nat.add_zero]
  simp only [words, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.reducePow, and_self]

/-- `phase` read from the status word and `_admitted`. -/
theorem phase_words (hash : c.slot = mapSlot) (x : Devm) (id : Nat) :
    phase c (words s x) id =
      if sto x s.currentTarget (mapSlot id 5) / 2^64 % 256 ≠ 0 then .retired
      else if admittedFlag (sto x s.currentTarget) id then .enabled else .fresh := by
  have hera := eraOf_words s x
  obtain ⟨r0,a0⟩ := status_reads (s := s) hash x id
  unfold phase admittedFlag
  dsimp only
  rw [r0, a0, hera]
  rfl

/-- Enabling consults the submitted profile's code at the state the presence
check ran in (`u`); its ID is computed from the descriptor supplied to this call. -/
def TargetEnvironment (s : Sevm) (u : Devm) (e : Agile.Env) : Prop :=
  switch s = .enable → ProfileEnvironmentAt e u (targetId s) (proposed s)

theorem permittedSwitch (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (observed : cdw s 228 ≠ 0 → PresentFor u (targetId s) (proposed s))
    (pre : RepAt c (words s b) m r (target s)) (env : TargetEnvironment s u e) :
    Agile.canSwitch (switch s) (m.catalog (target s)) = true ∧
      (switch s == Agile.Switch.retire || Agile.present e (target s)) = true := by
  have before : m.catalog (target s) =
      if admittedFlag (sto b s.currentTarget) (targetId s) then Agile.Phase.enabled else .fresh := by
    rw [← pre.catalog, ident_target, phase_words hash, ite_eq_right (fun h => h auth.unretired)]
  rw [before]
  by_cases off : cdw s 228 = 0
  · rw [switch,ite_eq_left off]
    split <;> exact ⟨rfl,rfl⟩
  rw [Effect,ite_eq_right off] at effect
  have on : switch s = .enable := ite_eq_right off
  rw [on,ite_eq_right effect.fresh]
  refine ⟨rfl,?_⟩
  change Agile.present e (target s) = true
  exact profile_law_at (env on) (cdw_lt ..)
    (presentFor_observed auth.adapter auth.dependency (observed off)) _ (ident_target s).symm
    (kind_target s).symm

end Blanc.Lift.FlatSafeOwner.Config
