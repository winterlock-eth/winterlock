import FlatV.TagInit
import FlatV.TraceMember

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c c' : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme} {w : Flat.Storage.Words}

theorem Tags.transport (tags : Tags c w r v) (eq : c'.slot = c.slot) : Tags c' w r v := by
  obtain ⟨row,epoch,admission⟩ := tags
  constructor <;> simp only [rowWords,groupWords,eq] at * <;> assumption

/-- Only the mapping slot function affects these three bounds. A new
codec can change the plan and stamps without invalidating the bounds. -/
def Watched (reads : Agile.Row → Scheme → Prop) (w : Flat.Storage.Words) : Prop :=
  ∀ r v, reads r v → ∀ c : Codec, c.slot = mapSlot → Tags c w r v

theorem Watched.initial {p : Profile} {pk : Nat} (raw : Init.Writes s d p pk)
    (dis : Init.Distinct s p pk) (reusable : p.oneTime = false)
    (frames : ∀ r v, reads r v → Init.Frame s p pk r v) : Watched reads (words s d) := by
  intro r v read c hash
  exact (Init.tags raw dis reusable (frames r v read)).transport hash

/-- A collision between two different mapping bases would make the
admission and permanent retirement of one scheme share a word. -/
theorem admission_collision {id : Nat} (small : id < 2^256)
    (same : mapSlot id 5 % 2^256 = mapSlot id 6 % 2^256) : Encoding.Clash [id,5] [id,6] := by
  rw [Nat.mod_eq_of_lt (show mapSlot id 5 < 2^256 from Hk_lt _),
    Nat.mod_eq_of_lt (show mapSlot id 6 < 2^256 from Hk_lt _)] at same
  refine ⟨?_,by simpa only [OwnerEvm.words,List.append_nil,mapSlot] using same⟩
  intro eq
  have wrong := words_inj _ _ (by simp; exact small) (by simp; exact small) eq
  simp at wrong

def SeparateAdmission (s : Sevm) (reads : Agile.Row → Scheme → Prop) :=
  cdw s 0 / 2^224 = Config.selector → cdw s 228 = 0 →
    ∀ r v, reads r v → Agile.ident v = Config.targetId s →
    mapSlot (Config.targetId s) 5 % 2^256 ≠ mapSlot (Config.targetId s) 6 % 2^256

theorem separated_or_collision (s : Sevm) (reads : Agile.Row → Scheme → Prop) :
    SeparateAdmission s reads ∨ Encoding.Clash [Config.targetId s,5] [Config.targetId s,6] := by
  by_cases eq : mapSlot (Config.targetId s) 5 % 2^256 = mapSlot (Config.targetId s) 6 % 2^256
  · exact .inr (admission_collision (by unfold Config.targetId profileHash; exact Hk_lt _) eq)
  exact .inl (fun _ _ _ _ _ _ => eq)

end Blanc.Lift.FlatSafeOwner
