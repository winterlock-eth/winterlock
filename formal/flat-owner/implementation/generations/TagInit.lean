import FlatV.TagState
import FlatV.InitStorage

namespace Blanc.Lift.FlatSafeOwner.Init
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 250000

/-- An empty tag and the root's packed tag both have epoch zero.
The only admission is in generation one. -/
theorem tags_of_reads {c : Codec} {w : Flat.Storage.Words} {id pk : Nat}
    {r : Agile.Row} {v : Scheme} (raw : BootstrapReads c w id pk r v) : Tags c w r v := by
  have generation : era.read w = 1 := by simp [era,Field.read,raw.generation]
  refine ⟨?_,?_,?_⟩
  · rw [generation]
    simp only [rowEra,Field.read,raw.row]
    split <;> decide
  · intro _
    have zero : rowEpoch.read (rowWords c w r) = 0 := by
      simp only [rowEpoch,Field.read,raw.row]
      split <;> decide
    rw [zero]
    exact Nat.zero_le _
  · rw [generation,raw.admittedAt]
    split <;> decide

theorem tags {s : Sevm} {d : Devm} {p : Profile} {pk : Nat} {r : Agile.Row} {v : Scheme}
    (raw : Writes s d p pk) (dis : Distinct s p pk) (reusable : p.oneTime = false)
    (frame : Frame s p pk r v) : Tags (codec s p pk) (words s d) r v :=
  tags_of_reads (bootstrap_reads raw dis reusable frame)

end Blanc.Lift.FlatSafeOwner.Init
