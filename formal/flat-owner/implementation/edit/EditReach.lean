import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem reach {a b1 c e f : B256} (fork : CoveredFork s.benvStat.fork)
    (nz : keyWord s 68 0 ≠ 0)
    (run : SFunc.Run prog s (St b (a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0ce6_c61 (.returned d)) :
    ∃ checked after gas ret stack,
      checked.getStor = b.getStor ∧
      SFunc.Run prog s (St checked (Nat.toB256 68 :: ret :: stack) checked.memory gas) t_1d3d_c122 (.returned after) ∧
      ∃ base m g x y z, SFunc.RunCut prog s [] (St base (x :: y :: z :: a :: b1 :: c :: e :: f :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) m g) t_0f76_c15 (.done (.returned d)) := by
  have p := run.cut
  ow at p
  obtain ⟨d1,Y,_,h1,len,_,p⟩ := skip (k := 74) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons rfl .nil))) p
  change Y.length = 1 at len
  obtain ⟨x1,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  ow at p
  obtain ⟨d2,Y,_,h2,len,_,p⟩ := skip (k := 74) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons rfl .nil))) p
  change Y.length = 1 at len
  obtain ⟨x2,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  ow at p
  obtain ⟨d3,Y,_,h3,len,_,p⟩ := skip (k := 120) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  simp only [List.length_cons,List.length_nil,List.drop_succ_cons,List.nil_append] at p
  ow at p
  obtain ⟨d4,Y,_,h4,len,_,p⟩ := skip (k := 59) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 1 at len
  obtain ⟨x4,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  ow at p
  obtain ⟨d5,Y,_,h5,len,_,p⟩ := skip (k := 91) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  simp only [List.length_cons,List.length_nil,List.drop_succ_cons,List.nil_append] at p
  ow at p
  rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
  · onorm at bad
    change cdw s 68 ≠ 0 at nz
    have := cdw_lt s 68
    simp only [Nat.reducePow] at this
    omega
  ow at p
  obtain ⟨d6,Y,_,h6,len,⟨gas,val⟩,p⟩ := skip (k := 122) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons rfl .nil))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  simp only [List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  onorm at val p
  refine ⟨d5,d6,gas,_,_,?_,val,?_⟩
  · rw [h5,h4,h3,h2,h1]
  simp only [List.set,Fin.val_zero,Fin.val_one,List.drop_succ_cons,List.drop_zero] at p
  ow at p
  obtain ⟨d7,Y,_,h7,len,_,p⟩ := skip (k := 106) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨x7,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨_,_,p⟩
  · ow at p
    obtain ⟨d8,Y,_,h8,len,_,p⟩ := skip (k := 96) fork (by decide) (by decide) rfl rfl
      (by exact (.cons trivial (.cons trivial (.cons rfl .nil)))) p
    change Y.length = 1 at len
    obtain ⟨x8,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
    ow at p
    obtain ⟨d9,Y,_,h9,len,_,p⟩ := skip (k := 59) fork (by decide) (by decide) rfl rfl
      (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
    change Y.length = 1 at len
    obtain ⟨x9,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
    ow at p
    obtain ⟨d10,Y,_,h10,len,_,p⟩ := skip (k := 91) fork (by decide) (by decide) rfl rfl
      (by exact (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil))))))) p
    change Y.length = 0 at len
    obtain rfl := List.length_eq_zero_iff.mp len
    simp only [List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
    ow at p
    obtain ⟨d11,Y,_,h11,len,_,p⟩ := skip (k := 99) fork (by decide) (by decide) rfl rfl
      (by exact (.cons trivial (.cons trivial (.cons rfl .nil)))) p
    change Y.length = 1 at len
    obtain ⟨x11,rfl⟩ := List.length_eq_one_iff.mp len
    simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at p
    exact ⟨_,_,_,_,_,_,p⟩
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at p
  exact ⟨_,_,_,_,_,_,p⟩

end Blanc.Lift.FlatSafeOwner.Edit
