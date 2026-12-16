import FlatV.TagState
import FlatV.InitStorage

namespace Blanc.Lift.FlatSafeOwner.Init
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 250000

/-- After creation every queried row tag word and admission word is zero and the
era is one. -/
theorem tags_of_reads {c : Codec} {w : Flat.Storage.Words} {r : Agile.Row} {v : Scheme}
    (raw : BootstrapReads c w r v) : Tags c w r v := by
  obtain ⟨_,one,_,_⟩ := bootstrap_word raw
  have tag : (rowWords c w r) 3 = 0 := raw.row
  have admitted : statusWords c w (Agile.ident v) 0 = 0 := raw.admittedAt
  refine ⟨?_,?_,?_⟩
  · simp only [rowEra,Field.read,tag,one]
    decide
  · intro _
    simp only [rowEpoch,Field.read,tag]
    exact Nat.zero_le _
  · simp only [statusAdmitted,Field.read,admitted,one]
    decide

/-- The member's creation leaves every queried read with these bounds. -/
theorem tags {s : Sevm} {d : Devm} {pk : Nat} {head : Nat → Local.Group → Nat} {r : Agile.Row} {v : Scheme}
    (w : _root_.Blanc.Lift.Init.Member.Written s d) (started : s.benvStat.time.toNat % 2^64 ≠ 0)
    (blank : head r.group ⟨0, []⟩ = 0) (away : _root_.Blanc.Lift.Init.Member.Away r v) :
    Tags (_root_.Blanc.Lift.Init.Member.codec s pk head) (sto d s.currentTarget) r v :=
  tags_of_reads (_root_.Blanc.Lift.Init.Member.bootstrap_reads w started blank away)

end Blanc.Lift.FlatSafeOwner.Init
