import FlatV.D6Decode
import FlatV.D6Input
namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag flag : B256}
    {S : List B256} {p : Profile} {key digest index height : Nat} {sig : Bytes}

private theorem multiply {n : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 24 :: Nat.toB256 n :: tag :: S) M G)
      t_03ea_c15 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (24*n) :: S) M gas := by
  have q := run.cut
  ow at q
  obrto q with good
  · ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    exact (SFunc.RunCutP.false_of_noOk q (by decide)).elim
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  onorm at eq
  rw [Nat.mul_comm n 24] at eq
  cases eq
  exact ⟨_,rfl⟩

private theorem addHead {n : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 1240 :: Nat.toB256 n :: tag :: S) M G)
      t_0401_c16 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 (1240+n) :: S) M gas := by
  have q := run.cut
  ow at q
  obrto q with good
  · ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    exact (SFunc.RunCutP.false_of_noOk q (by decide)).elim
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  onorm at eq
  rw [Nat.add_comm n 1240] at eq
  cases eq
  exact ⟨_,rfl⟩

theorem rejected (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (Nat.toB256 0 :: (args s ++ tag :: S)) M G)
      t_01f5_c8 (.done (.returned d))) : False := by
  simp only [args,List.cons_append,List.nil_append] at q
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  simp only [List.set] at eq
  cases eq
  exact ok.ne (St.stack ..) rfl

private theorem short5 (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
       t_00dc_c5 (.done (.returned d))) : flag = 0 := by
  ow at q
  rcases ric_branch q with ⟨bad,_,q⟩ | ⟨good,_,q⟩
  · ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    exact (rejected ok q).elim
  exact eqCheck_ne_zero good

private theorem short4 (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
       t_00b8_c4 (.done (.returned d))) : flag = 0 := by
  ow at q
  obrto q with good
  · exact good
  exact (good (short5 ok q)).elim

private theorem short3 (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
       t_009f_c3 (.done (.returned d))) : flag = 0 := by
  ow at q
  obrto q with good
  · exact good
  exact (good (short4 ok q)).elim

private theorem short2 (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (flag :: Nat.toB256 0 :: (args s ++ tag :: S)) M G)
       t_0091_c2 (.done (.returned d))) : flag = 0 := by
  ow at q
  obrto q with good
  · exact good
  exact (good (short3 ok q)).elim

theorem bounds (canonical : Canonical s p key digest index height sig)
    (hh : height < 256) (hi : index < 2^64) (ok : Good d)
    (run : SFunc.Run prog s (St b (args s ++ tag :: S) M G) t_0081_c12 (.returned d)) :
    p.parameters = 0 ∧ 0 < height ∧ height ≤ 64 ∧ index < 2^height ∧
      sig.length = 1240 + 24*height ∧ ∃ g, SFunc.RunCut prog s []
        (St b (Nat.toB256 0 :: (args s ++ tag :: S)) M g) t_00e8_c5 (.done (.returned d)) := by
  have q := run.cut
  simp only [args,List.cons_append,List.nil_append] at q
  ow at q
  obrto q with params
  swap
  · exact (params (short2 ok q)).elim
  ow at q
  obrto q with nz
  swap
  · exact (nz (short3 ok q)).elim
  ow at q
  obrto q with heightOk
  swap
  · exact (heightOk (short4 ok q)).elim
  ow at q
  obrto q with fits
  swap
  · exact (fits (short5 ok q)).elim
  ow at q
  obtain ⟨_,_,a,q⟩ := enter (k := 15) (by decide) rfl q
  onorm at params nz heightOk fits a
  have hmask : cdw s 164 % 256 = height := by rw [canonical.height,Nat.mod_eq_of_lt hh]
  have imask : cdw s 132 % 18446744073709551616 = index := by rw [canonical.index]; exact Nat.mod_eq_of_lt hi
  rw [hmask] at nz a
  rw [mask8,hmask] at heightOk
  rw [imask,hmask,Nat.mod_eq_of_lt (by have := Nat.div_le_self index (2^height); omega)] at fits
  have limit := Nat.lt_of_div_eq_zero (Nat.two_pow_pos _) fits
  obtain ⟨_,rfl⟩ := multiply a
  ow at q
  obtain ⟨_,_,a,q⟩ := enter (k := 16) (by decide) rfl q
  onorm at a
  obtain ⟨_,rfl⟩ := addHead a
  ow at q
  rcases ric_branch q with ⟨bad,_,q⟩ | ⟨good,_,q⟩
  · ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    exact (rejected ok q).elim
  have length := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero good))
  refine ⟨canonical.parameters.symm.trans params,by omega,by omega,limit,?_,_,q⟩
  rw [← canonical.length]
  exact toB256_eq_of_lt (cdw_lt ..) (by omega) length

end Blanc.Lift.D6Profile
