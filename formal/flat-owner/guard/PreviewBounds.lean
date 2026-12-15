import FlatV.PreviewGate
import OwnerEvm.ReturnWord

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {cfg : Input} {b d : Devm} {M : Mem} {G n : Nat} {tag : B256} {S : List B256}

private theorem modulo (small : n < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 n :: Nat.toB256 128 :: tag :: S) M G)
      t_118a_c49 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (n%128) :: S) M g := by
  have p := run.cut
  ow at p
  obr p with nz
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [← show Nat.toB256 n % Nat.toB256 128 = Nat.toB256 (n%128) by
    rw [mod_eq _ _ (by decide),Nat.mod_eq_of_lt (by omega : n < 2^256),
      Nat.mod_eq_of_lt (by decide : 128 < 2^256)]]
  exact ⟨_,rfl⟩

private theorem product
    (run : SFunc.Run prog s (St b (Nat.toB256 128 :: Nat.toB256 256 :: tag :: S) M G)
      t_11ef_c32 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 32768 :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with valid
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem test {flag : B256} (ok : Good d)
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_0529_c4 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s []
      (St b (Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M g)
      t_0539_c4 (.done (.returned d)) := by
  simp only [inputs,List.cons_append,List.nil_append] at p ⊢
  ow at p
  obr p with pass
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  obtain ⟨_,p⟩ := ric_dest p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_push step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_dup rfl step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_dup rfl step
  exact ⟨eqCheck_ne_zero pass,_,p⟩

private theorem early {flag : B256} (ok : Good d) (bad : flag ≠ 0)
    (p : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_04f5_c3 (.done (.returned d))) : False := by
  ow at p
  obrto p with h
  · exact bad h
  exact bad (test (cfg:=cfg) ok p).1

theorem bounds (ok : Good d) (small : cfg.size < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M G)
      t_04b0_c20 (.done (.returned d))) :
    0 < cfg.size ∧ cfg.size % 128 = 0 ∧ cfg.size ≤ 32768 ∧
    ∃ g, SFunc.RunCut prog s []
      (St b (Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 :: (inputs cfg ++ tag :: S)) M g)
      t_0539_c4 (.done (.returned d)) := by
  simp only [inputs,List.cons_append,List.nil_append] at p
  ow at p
  obr p with cap
  · exact (by decide : Nat.toB256 0 - Nat.toB256 256 ≠ 0) cap |>.elim
  ow at p
  obrto p with empty
  swap
  · exact (early (cfg:=cfg) ok empty p).elim
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=49) (by decide) rfl p
  obtain ⟨_,rfl⟩ := modulo small a
  ow at p
  obrto p with partialFlag
  swap
  · exact (partialFlag (test (cfg:=cfg) ok p).1).elim
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=32) (by decide) rfl p
  obtain ⟨_,rfl⟩ := product a
  ow at p
  obr p with limit
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (returned ok p rfl).elim
  obtain ⟨_,p⟩ := ric_dest p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_push step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_dup rfl step
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_dup rfl step
  onorm at empty partialFlag limit
  exact ⟨by omega,by omega,by omega,_,p⟩

end Blanc.Lift.FlatTransactionGuard
