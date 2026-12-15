import FlatV.HookSlice
import FlatV.RetireHash

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem validateAddress {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_0c1d_c44 (.returned d)) :
    ∃ gas v, d = St b (v :: S) M gas := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=56) (by decide) rfl p
  rw [← toB256_toNat (Sevm.dataWord s x)] at a
  obtain ⟨_,rfl,_⟩ := address (B256.toNat_lt _) a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,_,rfl⟩

theorem validateOperation {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_0d4f_c46 (.returned d)) :
    ∃ gas v, d = St b (v :: S) M gas := by
  have p := run.cut
  ow at p
  obrto p with good
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,_,rfl⟩

theorem copyData {x y : B256} (room : Room M 128 0)
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_0ca6_c45 (.returned d)) :
    ∃ gas v m f, d = St b (v :: S) m gas ∧ Room m f (2^128+64) := by
  obtain ⟨wf,fp,_,_⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with size
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obr p with pointer
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obr p with fits
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  rw [← toB256_toNat (Sevm.dataWord s x)] at size eq
  have high := B256.toNat_lt (Sevm.dataWord s x)
  onorm at size eq
  rw [fp] at eq
  onorm at eq
  let mask : Nat := 2^256-32
  let rounded := (63 + (mask &&& ((Sevm.dataWord s x).toNat + 31))) % 2^256
  have cap : rounded &&& mask ≤ (Sevm.dataWord s x).toNat+94 := by
    refine Nat.and_le_left.trans ((Nat.mod_le _ _).trans ?_)
    have bound : (mask &&& ((Sevm.dataWord s x).toNat + 31)) ≤ (Sevm.dataWord s x).toNat + 31 := Nat.and_le_right
    omega
  cases eq
  refine ⟨_,_,_,128+(rounded &&& mask),rfl,by mem_disch,?_,by omega,by omega⟩
  mem_simp
  rfl

end Blanc.Lift.FlatTransactionGuard.Hook
