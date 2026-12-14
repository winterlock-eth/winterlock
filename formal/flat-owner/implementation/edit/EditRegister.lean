import FlatV.EditEnc
import FlatV.EditFact

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

private theorem link {m : Mem} {x y z : B256}
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: x :: y :: z :: tag :: S) m G)
      t_36c4_c152 (.returned d)) (room : Room m f (192+416)) (keep : Keeps M m f) :
    ∃ m' gas, d = St b (Nat.toB256 (192+f) :: S) m' gas ∧
      Room m' f (192+416) ∧ Keeps M m' f := by
  obtain ⟨_,_,eq,r,k⟩ := linkEncoding room run
  exact ⟨_,_,eq,r,keep.thenKeep k le_rfl⟩

theorem register {domain zero head extra authority prior : B256} {ptr target : Nat}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f 608)
    (p : SFunc.RunCut prog s [] (St b (domain :: zero :: head :: extra :: authority :: prior ::
      Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G) t_1fc7_c143 (.done (.returned d))) :
    ∃ c m g x y a, Room m (f+480) 128 ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St c (x :: y :: a :: head :: extra :: authority :: prior ::
        Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g) t_2018_c143 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 152) (by decide) rfl p
  obtain ⟨m,_,rfl,⟨wf',fp',_,_⟩,keep⟩ := link (M := M) a
    ⟨by mem_disch,fp,lo,hi⟩ (by intro i l u; rfl)
  ow at p
  okec at p
  onorm at p
  rw [fp'] at p
  onorm at p
  mem_simp at p
  onorm at p
  ow at p
  obtain ⟨d2,Y,_,h2,len,⟨gas,reg⟩,p⟩ := skip (k := 153) fork (by decide) (by decide) rfl rfl
    (by exact (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨x2,rfl⟩ := List.length_eq_one_iff.mp len
  simp only [List.cons_append,List.length_cons,List.length_nil,List.drop_succ_cons,List.drop_zero,List.nil_append] at p
  onorm at reg
  mem_simp at reg
  onorm at reg
  have result := stamp (n := 128) (f := f+288)
    (run := reg)
  obtain ⟨r,k⟩ := result ⟨by mem_disch,by mem_simp; congr 1; omega,by omega,by omega⟩
  rw [show f+288+192 = f+480 by omega] at r
  refine ⟨_,_,_,_,_,_,r,keep.thenKeep (Keeps.thenKeep ?_ k (by omega)) le_rfl,p⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
