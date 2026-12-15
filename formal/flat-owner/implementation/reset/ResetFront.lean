import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector : Nat := 0x8b66853c

def args (s : Sevm) := [sliceLen s 196, slicePtr s 196, sliceLen s 164, slicePtr s 164,
  Nat.toB256 36, Nat.toB256 (cdw s 4)]

private theorem tuple {x last : B256}
    (run : SFunc.Run prog s (St b (x :: last :: tag :: S) M G) t_2e75_c122 (.returned d)) :
    ∃ g, d = St b (x :: S) M g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem arguments
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_2e85_c70 (.returned d)) :
    ∃ g, d = St b (args s ++ S) M g ∧ cdw s 4 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,signer⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 122) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl⟩ := tuple a
  iterate 2
    ow at p
    obr p with size
    ow at p
    obtain ⟨_,_,slice,p⟩ := call (k := 118) (by decide) rfl p
    onorm at slice
    obtain ⟨_,rfl⟩ := readSlice slice
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  exact ⟨_,rfl,signer⟩

/-- Dispatch and ABI checks for reset. The two proof slices are taken
from their dynamic offsets in the supplied calldata. -/
theorem dispatch (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ base gas M tag tail after, base.getStor = b.getStor ∧ after.getStor = d.getStor ∧
      base.logs = b.logs ∧ d.logs = after.logs ∧
      cdw s 4 < 2^128 ∧ Space M 200000 ∧
      SFunc.Run prog s (St base (args s ++ tag :: tail) M gas) t_0aad_c71 (.returned after) := by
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
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
  swap
  · onorm at bad
    omega
  ow at p
  rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
  · onorm at bad
    omega
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
  swap
  · onorm at bad
    omega
  ow at p
  obrto p with first
  swap
  · onorm at first
    omega
  ow at p
  obrto p with second
  swap
  · onorm at second
    omega
  ow at p
  obrto p with third
  · onorm at third
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 70) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,signer⟩ := arguments dec
  ow at p
  obtain ⟨gas,after,main,p⟩ := call (k := 71) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,gas,_,_,_,after,rfl,rfl,rfl,rfl,signer,⟨128,by mem_disch,?_,by decide,by decide⟩,main⟩
  mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
