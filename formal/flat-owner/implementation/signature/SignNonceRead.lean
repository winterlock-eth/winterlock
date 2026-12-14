import FlatV.SignReturn

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem nonceRead {a b1 c e : B256} {out : Bytes}
    (room : Room M 738 1000000) (bound : out.length < 2^256) (data : b.returnData = out)
    (p : SFunc.RunCut prog s [] (St b
      (a :: b1 :: c :: e :: Nat.toB256 (nonce s + 1) :: Nat.toB256 (nonce s) :: S)
      (M.write 738 (out.take 32)) G) t_1658_c129 (.done (.returned d))) :
    32 ≤ out.length ∧ Bytes.toB256 (out.take 32) = Nat.toB256 (nonce s+1) ∧
    ∃ m gas, Space m 100000 ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 (nonce s) :: S) m gas) t_16b3_c24 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_write_disj,fp,data] at p
  onorm at p
  obtain ⟨_,_,a1,p⟩ := call (k := 147) (by decide) rfl p
  rw [Nat.add_comm 738 out.length] at a1
  obtain ⟨_,rfl,minLen,maxLen⟩ := decode bound (by decide : (738:Nat) < 2^256) a1
  ow at p
  obrto p with good
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  have eq := eqCheck_ne_zero good
  unfold mword at eq
  have len : (out.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left minLen]
  mem_simp at eq
  refine ⟨minLen,eq,_,_,?_,p⟩
  let sz := Nat.toB256 (out.length + 31) &&& ~~~Nat.toB256 31
  have limit : sz.toNat ≤ out.length + 31 := by
    unfold sz
    rw [Blanc.B256.toNat_and,toNat_toB256']
    exact Nat.le_trans Nat.and_le_left (Nat.mod_le ..)
  refine ⟨738 + sz.toNat,by mem_disch,?_,by omega,by omega⟩
  have word : Nat.toB256 738 + sz = Nat.toB256 (738 + sz.toNat) := by
    rw [← add_eq 738 sz.toNat,toB256_toNat]
  rw [word]
  mem_simp

end Blanc.Lift.FlatSafeOwner.Sign
