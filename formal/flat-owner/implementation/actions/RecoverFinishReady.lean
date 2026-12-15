import FlatV.ResetFacts
import FlatV.UpdateWriteManager
import FlatV.ResetBegin
import FlatV.ResetInstall

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm
open Edit (put HeadUpdate countAt factHash)
open Reset (beginWords beginBase rootFields)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm}

def OffBegin (s : Sevm) (j : Nat) : Prop :=
  j % 2^256 ≠ 0 ∧ j % 2^256 ≠ 1 ∧ j % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256

/-- All storage and code assumptions are evaluated before the reset.
The new admission is written by the bytecode itself. -/
structure Ready (s : Sevm) (b : Devm) : Prop where
  enabled : Enabled s b (cdw s 100)
  tombstone : OffBegin s (mapSlot (cdw s 100) 6)
  profile : ProfileApart (cdw s 100) (OffBegin s)
  safe : Update.SafeProfile (cdw s 68) (beginWords s (words s b)) (cdw s 100)
  countBound : countAt (cdw s 68) (beginWords s (words s b)) < 2^64
  authNZ : factHash 3 (stored s b (cdw s 4)).id ≠ 0
  extraNZ : factHash 4 (cdw s 100) ≠ 0
  stampNZ : ∀ v, HeadUpdate (cdw s 68) (rootFields s) (beginWords s (words s b)) v →
    Update.stamp s (cdw s 68) (rootFields s) (beginWords s (words s b)) v
      (stored s b (cdw s 4)).stamp (factHash 3 (stored s b (cdw s 4)).id) (factHash 4 (cdw s 100)) ≠ 0
  dateNZ : ∀ v, HeadUpdate (cdw s 68) (rootFields s) (beginWords s (words s b)) v →
    Edit.dateHash (Reset.priorRoot s b)
      (Update.stamp s (cdw s 68) (rootFields s) (beginWords s (words s b)) v
        (stored s b (cdw s 4)).stamp (factHash 3 (stored s b (cdw s 4)).id) (factHash 4 (cdw s 100)))
      s.benvStat.number ≠ 0

theorem Ready.preserved (ok : Ready s b) (pr : Preserves b u) : Ready s u := by
  refine ⟨ok.enabled.preserved pr,ok.tombstone,ok.profile,?_,?_,?_,ok.extraNZ,?_,?_⟩
  · rw [pr.words_eq]; exact ok.safe
  · rw [pr.words_eq]; exact ok.countBound
  · unfold stored; rw [pr.words_eq]; exact ok.authNZ
  · unfold stored; rw [pr.words_eq]; exact ok.stampNZ
  · unfold stored Reset.priorRoot; rw [pr.words_eq]; exact ok.dateNZ

theorem Ready.afterBegin (ok : Ready s b) (_era : cdw s 36 < 2^64)
    (same : words s u = beginWords s (words s b)) (code : ∀ a, u.getCode a=b.getCode a) :
    Enabled s u (cdw s 100) := by
  have keep : ∀ j, OffBegin s j → words s u j = words s b j := by
    intro j h
    rw [same]
    simp only [beginWords,beginBase,ite_eq_right h.2.2,ite_eq_right h.2.1,ite_eq_right h.1]
  refine ok.enabled.of_reads ⟨?_,?_⟩ (profile_eq ok.profile keep) (funext code)
  · change words s u _ % 2^64 = words s u 0 % 2^64
    rw [same]
    simp only [beginWords,beginBase,Nat.zero_mod,Nat.zero_ne_one,↓reduceIte]
    split_ifs <;> simp only [put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,
      Nat.add_zero,Nat.reducePow,Nat.mul_add_mod]
  · change words s u _ % 256 = 0
    rw [keep _ ok.tombstone]
    exact ok.enabled.gate.unretired

end Blanc.Lift.FlatSafeOwner.Live.Recover
