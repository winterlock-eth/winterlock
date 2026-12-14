import FlatV.EditEnc

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

private theorem bump {x : B256}
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_33d9_c117 (.returned d)) :
    ∃ r g, d = St b (r :: S) M g := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨_,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,_,rfl⟩

private theorem encode {m : Mem} {x y z u v w : B256}
    (run : SFunc.Run prog s (St b (Nat.toB256 (f+96+32) :: x :: y :: z :: u :: v :: w :: tag :: S) m G)
      t_361d_c140 (.returned d)) (room : Room m (f+96) (384+(96+n))) (keep : Keeps M m f) :
    ∃ m' gas, d = St b (Nat.toB256 (384+(f+96)) :: S) m' gas ∧
      Room m' (f+96) (384+(96+n)) ∧ Keeps M m' f := by
  rw [Nat.add_comm (f+96)] at run
  obtain ⟨_,_,eq,r,k⟩ := headEncoding room run
  exact ⟨_,_,eq,r,keep.thenKeep k (by omega)⟩

theorem advance {x y : B256} (fork : CoveredFork s.benvStat.fork) (room : Room M f (576+n))
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_1bf0_c97 (.returned d)) :
    Room d.memory (f+576) n ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [fp] at p
  onorm at p
  mem_simp at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 140) (by decide) rfl p
  obtain ⟨m,_,rfl,⟨wf',fp',_,_⟩,keep⟩ := encode (M := M) (n := n) a
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ (by intro i l u; unfold mword; mem_simp)
  ow at p
  okec at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 117) (by decide) rfl p
  obtain ⟨_,_,rfl⟩ := bump a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [St.memory]
  onorm
  simp only [fp']
  onorm
  mem_simp
  onorm
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,keep.thenKeep (g := f+96) ?_ (by omega)⟩
  · mem_simp
    congr 1
    omega
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
