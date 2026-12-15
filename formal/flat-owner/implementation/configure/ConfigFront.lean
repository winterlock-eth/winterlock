import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector : Nat := 0x1407f688

private theorem boolean {x : Nat} (lt : x < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: tag :: S) M G) t_28a4_c119 (.returned d)) :
    ∃ g, d = St b S M g ∧ x ≤ 1 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,rfl,?_⟩
  onorm at h
  split_ifs at h <;> omega

private theorem arguments
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_28f6_c83 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 292) :: sliceLen s 260 :: slicePtr s 260 ::
      Nat.toB256 (cdw s 228) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: S) M g ∧
      cdw s 4 < 2^128 ∧ cdw s 292 < 2^128 ∧ cdw s 228 ≤ 1 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 114) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 118) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl⟩ := Edit.tuple a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 119) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,valid⟩ := boolean (cdw_lt ..) a
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,slice,p⟩ := call (k := 116) (by decide) rfl p
  onorm at slice
  obtain ⟨_,rfl⟩ := readSlice slice
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 114) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h2⟩ := arg128 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,h1,h2,valid⟩

/-- Dispatch and ABI checks for configure, including the canonical boolean
and the dynamic proof slice at calldata offset 260. -/
theorem dispatchFull (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ base gas M tag tail after, base.getStor = b.getStor ∧ after.getStor = d.getStor ∧
      base.logs = b.logs ∧ d.logs = after.logs ∧ base.error = b.error ∧ base.output = b.output ∧
      d.error = after.error ∧ d.output = after.output ∧
      cdw s 4 < 2^128 ∧ cdw s 292 < 2^128 ∧ cdw s 228 ≤ 1 ∧ Space M 100000 ∧
      SFunc.Run prog s (St base (Nat.toB256 (cdw s 292) :: sliceLen s 260 :: slicePtr s 260 ::
        Nat.toB256 (cdw s 228) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: tail) M gas)
        t_04d3_c84 (.returned after) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [selector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
    · onorm at bad
      omega
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 83) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,valid⟩ := arguments dec
  ow at p
  obtain ⟨gas,after,main,p⟩ := call (k := 84) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,gas,_,_,_,after,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h1,h2,valid,⟨128,by mem_disch,?_,by decide,by decide⟩,main⟩
  mem_simp

theorem dispatch (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ base gas M tag tail after, base.getStor = b.getStor ∧ after.getStor = d.getStor ∧
      cdw s 4 < 2^128 ∧ cdw s 292 < 2^128 ∧ cdw s 228 ≤ 1 ∧ Space M 100000 ∧
      SFunc.Run prog s (St base (Nat.toB256 (cdw s 292) :: sliceLen s 260 :: slicePtr s 260 ::
        Nat.toB256 (cdw s 228) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: tail) M gas)
        t_04d3_c84 (.returned after) := by
  obtain ⟨_,_,_,_,_,_,init,final,_,_,_,_,_,_,hs,ht,valid,start,body⟩ :=
    dispatchFull image fresh sel run
  exact ⟨_,_,_,_,_,_,init,final,hs,ht,valid,start,body⟩

end Blanc.Lift.FlatSafeOwner.Config
