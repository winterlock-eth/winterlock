import FlatV.EditRegister
import FlatV.EditAdvance

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem relay {extra authority prior : B256} {ptr target : Nat} (fork : CoveredFork s.benvStat.fork)
    {f : Nat} (room : Room M f 1344)
    (run : SFunc.Run prog s (St b (extra :: authority :: prior :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S)
        M G) t_1f53_c100 (.returned d)) :
    ∃ c m g x y a head, Room m (f+1216) 128 ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St c (x :: y :: a :: head :: extra :: authority :: prior ::
      Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g) t_2018_c143 (.done (.returned d)) := by
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  obtain ⟨_,c,h,p⟩ := call (k := 97) (by decide) rfl p
  obtain ⟨⟨wf,fp,lo,hi⟩,keep⟩ := advance (n := 768) fork room h
  obtain ⟨Y,hY,len⟩ := h.entry_stack_below id cert_check fork (k := 97) rfl rfl
    (List.take_append_drop 3 _).symm (by exact .cons trivial (.cons trivial (.cons rfl .nil)))
  change Y.length = 1 at len
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
  rw [St.stack] at hY
  rw [St.self hY rfl] at p
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp] at p
  onorm at p
  mem_simp at p
  rw [fp] at p
  onorm at p
  have result := register (f := f+736) (ptr := ptr) (target := target) fork (p := p)
  obtain ⟨_,_,_,_,_,_,r,k,p⟩ := result ⟨by mem_disch,by mem_simp; congr 1; omega,by omega,by omega⟩
  rw [show f+736+480 = f+1216 by omega] at r
  refine ⟨_,_,_,_,_,_,_,r,keep.thenKeep (Keeps.thenKeep (f := f+576) ?_ k (by omega)) (by omega),p⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
