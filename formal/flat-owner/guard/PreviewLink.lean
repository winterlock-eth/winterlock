import FlatV.PreviewBounds

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n i : Nat} {tag : B256} {S : List B256}
    {l : Guard.Link} {ls : List Guard.Link} {rest : Bytes}

private theorem read {v : Guard.Word} (bytes : s.data.drop i = Guard.word v ++ rest) :
    cdw s i = v.val ∧ s.data.drop (i+32) = rest := by
  have hw := Guard.word_length v
  constructor
  · unfold cdw
    rw [List.sliceD,bytes,List.takeD_eq_take _ (by rw [List.length_append,hw]; omega),
      List.take_left' hw,← toNat_toB256_of_le hw.le,Guard.word,B256.toB256_toBytes,
      B256.toNat_toB256_of_lt v.isLt]
  rw [← List.drop_drop,bytes,List.drop_left' hw]

theorem checkedAdd {x y : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M G)
      t_0f6a_c30 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (x+y) :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [add_eq,Nat.add_comm]
  exact ⟨_,rfl⟩

private theorem slice (small : i ≤ 24576)
    (run : SFunc.Run prog s (St b (Nat.toB256 132 :: Nat.toB256 n ::
      Nat.toB256 i :: Nat.toB256 (i+96) :: tag :: S) M G) t_0f7d_c31 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 96 :: Nat.toB256 (132+i) :: S) M g := by
  have p := run.cut
  ow at p
  obr p with x
  ow at p
  obr p with y
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [Nat.toB256_sub_toB256 (by omega) (by omega), Nat.add_sub_cancel_left,add_eq,Nat.add_comm i 132]
  exact ⟨_,rfl⟩

structure Frame (m : Mem) (j : Nat) (link : Guard.Link) : Prop where
  ctx : mword m j = Nat.toB256 link.context.val
  auth : mword m (j+32) = Nat.toB256 link.authority.val
  acc : mword m (j+64) = Nat.toB256 link.acceptance.val

private theorem decodeLink (room : Room M f (96+n)) (small : i ≤ 24576)
    (bytes : s.data.drop (132+i) = Guard.encode (l::ls) ++ rest)
    (run : SFunc.Run prog s (St b (Nat.toB256 (132+i) :: Nat.toB256 (132+i+96) ::
      tag :: S) M G) t_0fa4_c32 (.returned d)) :
    s.data.drop (132+(i+96)) = Guard.encode ls ++ rest ∧
    ∃ m g, d = St b (Nat.toB256 f :: S) m g ∧ Room m (f+96) n ∧ Frame m f l := by
  simp only [Guard.encode,List.flatMap_cons,Guard.bytes,List.append_assoc] at bytes
  obtain ⟨ctx,more⟩ := read bytes
  obtain ⟨auth,more⟩ := read more
  obtain ⟨acc,more⟩ := read more
  refine ⟨by simpa only [Guard.encode,Nat.add_assoc,Nat.reduceAdd] using more,?_⟩
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with span
  ow at p
  obr p with ptr
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  rw [fp] at eq
  onorm at eq
  rw [ctx,auth,show 64 + (132+i) = 132+i+32+32 by omega,acc] at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,?_⟩
  all_goals try unfold mword
  all_goals mem_simp

theorem readLink {prior : Guard.Word}
    (room : Room M f (96+n)) (small : i ≤ 24576)
    (bytes : s.data.drop (132+i) = Guard.encode (l::ls) ++ rest)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: Nat.toB256 prior.val :: Nat.toB256 0 ::
      (args s ++ tag :: S)) M G) t_046a_c4 (.done (.returned d))) :
    s.data.drop (132+(i+96)) = Guard.encode ls ++ rest ∧
    ∃ m g, Room m (f+96) n ∧ Frame m f l ∧
    SFunc.RunCut prog s [] (St b (Nat.toB256 f :: Nat.toB256 0 :: Nat.toB256 i :: Nat.toB256 prior.val :: Nat.toB256 0 ::
      (args s ++ tag :: S)) m g) t_0492_c4 (.done (.returned d)) := by
  simp only [args,List.cons_append,List.nil_append] at p ⊢
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=30) (by decide) rfl p
  obtain ⟨_,rfl⟩ := checkedAdd (x:=96) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=31) (by decide) rfl p
  rw [Nat.add_comm 96 i] at a
  obtain ⟨_,rfl⟩ := slice small a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=32) (by decide) rfl p
  rw [add_eq] at a
  obtain ⟨tail,_,_,rfl,left,words⟩ := decodeLink room small bytes a
  exact ⟨tail,_,_,left,words,p⟩

end Blanc.Lift.FlatTransactionGuard
