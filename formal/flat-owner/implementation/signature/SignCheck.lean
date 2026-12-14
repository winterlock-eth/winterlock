import FlatV.SignDigest
import FlatV.SignSplit
import FlatV.SignFront

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def message (s : Sevm) := decide (kind s = 2)

theorem asked_lt (s : Sevm) : asked s < 2^256 := by
  unfold asked
  split
  · exact cdw_lt ..
  · exact B256.toNat_lt _

theorem check (room : Room M 128 610) (hp : pos s < 2^65) (hs : size s < 2^64)
    (run : SFunc.Run prog s (St b (sliceLen s 36 :: slicePtr s 36 :: Nat.toB256 (asked s) ::
        tag :: S) M G) t_157e_c129 (.returned d)) :
    row s < 2^128 ∧ kind s ≤ 2 ∧ proofLen s ≤ 32768 ∧ start s + proofLen s ≤ size s ∧
    asked s = envelopeHash s (message s) ∧
    ∃ m gas, Room m (if kind s = 2 then 450 else 738) 1000000 ∧
      SFunc.RunCut prog s [] (St b (flag s :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 (kind s) :: Nat.toB256 (row s) :: Nat.toB256 (size s) :: Nat.toB256 (pos s) ::
        Nat.toB256 (asked s) :: tag :: S) m gas) t_15e3_c129 (.done (.returned d)) := by
  rw [show sliceLen s 36 = Nat.toB256 (size s) from (toB256_toNat _).symm,
      show slicePtr s 36 = Nat.toB256 (pos s) from (toB256_toNat _).symm] at run
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 145) (by decide) rfl p
  obtain ⟨_,_,_,rfl,hr,hk,hl,span⟩ := Sign.split hp hs a
  ow at p
  rw [show s.caller.toB256 = Nat.toB256 (account s) from (toB256_toNat _).symm] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 146) (by decide) rfl p
  rw [show (if kind s = 2 then 1 else 0 : Nat) = (if message s then 1 else 0) by simp [message]] at a
  obtain ⟨_,_,rfl,left⟩ := digest (message := message s) room hp hs a
  ow at p
  obr p with ok
  simp only [show (if message s then 1 else 0 : Nat) = (if kind s = 2 then 1 else 0) by simp [message]] at p
  have eq := eqCheck_ne_zero ok
  simp only [message,decide_eq_true_eq] at left
  refine ⟨hr,hk,hl,span,toB256_eq_of_lt (asked_lt s) ?_ eq.symm,_,_,left,p⟩
  unfold envelopeHash
  split <;> exact Hk_lt _

end Blanc.Lift.FlatSafeOwner.Sign
