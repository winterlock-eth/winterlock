import FlatV.ConfigModel

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {e : Agile.Env} {m : Agile.State}

/-- Only enabling consults the proposed profile's code. Its ID is computed
from the descriptor supplied to this call, so no prior registration is needed. -/
def TargetEnvironment (s : Sevm) (b : Devm) (e : Agile.Env) : Prop :=
  switch s = .enable →
    e.digest (profileDescriptor (proposed s)) = descriptorHash (profileDescriptor (proposed s)) ∧
    ∀ u : Devm, u.getStor = b.getStor → ProfileMatches u (proposed s) →
      e.observe (target s) = observeProfile u (proposed s)

theorem permittedSwitch (hash : c.slot = mapSlot) (auth : Authorized s b)
    (effect : Effect s b d) (pre : RepAt c (words s b) m (actor s) (target s))
    (env : TargetEnvironment s b e) :
    Agile.canSwitch (switch s) (m.catalog (target s)) = true ∧
      (switch s == Agile.Switch.retire || Agile.present e (target s)) = true := by
  have before : m.catalog (target s) =
      if words s b (mapSlot (targetId s) 5) % 2^64 = words s b 0 % 2^64 then
        Agile.Phase.enabled else Agile.Phase.fresh := by
    rw [← pre.catalog,phase,ident_target,hash]
    simp only [retired,admitted,era,Field.read,Nat.reduceMul,Nat.reducePow,Nat.div_one,
      auth.live,ne_eq,not_true_eq_false,↓reduceIte]
  rw [before]
  by_cases off : cdw s 228 = 0
  · rw [switch,ite_eq_left off]
    split <;> exact ⟨rfl,rfl⟩
  rw [Effect,ite_eq_right off] at effect
  have on : switch s = .enable := ite_eq_right off
  obtain ⟨digest,observe⟩ := env on
  obtain ⟨u,same,matched⟩ := effect.present
  rw [on,ite_eq_right effect.fresh]
  refine ⟨rfl,?_⟩
  change Agile.present e (target s) = true
  rw [Agile.present,observe u same matched,observeProfile]
  simp only [matched,↓reduceIte,Option.any_some,decide_eq_true_eq,ident_target,kind_target]
  exact ⟨rfl,digest.trans (descriptor_hash (p := proposed s) (cdw_lt ..))⟩

end Blanc.Lift.FlatSafeOwner.Config
