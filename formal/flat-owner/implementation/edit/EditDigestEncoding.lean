import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

private theorem encode_key {off : Nat}
    (room : Room M f (352+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: Nat.toB256 (f+160) :: tag :: S) M G)
      t_329e_c141 (.returned d)) :
    ∃ m gas, d = St b S m gas ∧ Room m f (352+n) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 132) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 115) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := arg64 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := arg8 a
  ow at p
  onorm at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩⟩
  mem_simp
  exact fp

theorem digestEncoding {x y z : B256}
    (room : Room M f (352+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: x :: y :: z :: tag :: S) M G)
      t_3405_c144 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+352) :: S) m gas ∧ Room m f (352+n) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 141) (by decide) rfl p
  rw [← toB256_toNat x,show 32+f+128 = f+160 by omega] at a
  obtain ⟨_,_,rfl,r⟩ := encode_key (f := f) (n := n) (run := a)
    ⟨by mem_disch,by mem_simp; exact fp,lo,hi⟩
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [show 32+f+320 = f+352 by omega]
  exact ⟨_,_,rfl,r⟩

end Blanc.Lift.FlatSafeOwner.Edit
