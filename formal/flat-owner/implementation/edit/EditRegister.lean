import FlatV.EditEnc
import FlatV.EditFact

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f : Nat} {tag : B256} {S : List B256}

/-- The field writer receives the exact nonzero registration stamp. -/
theorem register {domain hp extra authority prior ptr target digest epoch count : Nat} {zero : B256}
    (room : Room M f (608+managerSpace))
    (size : target < 2^128) (outside : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 domain :: zero :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G)
      t_1fc7_c143 (.done (.returned d))) :
    let ctx := contextHash domain target digest epoch count
    let hash := bindHash prior ctx authority extra
    hash ≠ 0 ∧ ∃ c m g y a, c.getStor = b.getStor ∧ Room m (f+480) (128+managerSpace) ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 hash :: y :: a :: Nat.toB256 hp :: Nat.toB256 extra ::
        Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g)
        t_2018_c143 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 152) (by decide) rfl p
  have head' : HeadAt (M.read 64 32).2 hp digest epoch count :=
    ⟨head.digestWord,head.epochWord,head.countWord⟩
  obtain ⟨m,_,rfl,⟨wf',fp',_,_⟩,keep,word⟩ := linkEncoding (M := (M.read 64 32).2) (n := 416+managerSpace) (f := f) (domain := domain)
    ⟨by mem_disch,fp,lo,hi⟩ size outside head' he hc a
  ow at p
  okec at p
  onorm at p
  rw [fp'] at p
  onorm at p
  mem_simp at p
  onorm at p
  ow at p
  obtain ⟨_,_,reg,p⟩ := call (k := 153) (by decide) rfl p
  onorm at reg
  mem_simp at reg
  onorm at reg
  have len : (2^256+(2^256+(192+f)-f)%2^256-32)%2^256 = 160 := by omega
  simp only [Nat.reducePow] at len
  simp only [len,Nat.add_comm 32 f,word,List.set] at reg
  have result := stamp (n := 128+managerSpace) (f := f+288)
    (context := contextHash domain target digest epoch count)
    (authority := authority) (extra := extra) (run := reg)
  obtain ⟨nz,_,_,rfl,r,k⟩ := result
    ⟨by mem_disch,by mem_simp; congr 1; omega,by omega,by omega⟩
    (by omega)
    (by unfold mword; mem_simp)
    (by unfold mword; rw [Nat.add_comm (192+f) 32]; mem_simp)
    (by unfold mword; rw [show 192+f+64 = 32+(32+(192+f)) by omega]; mem_simp)
  rw [show f+288+192 = f+480 by omega] at r
  have old : Keeps M m f := fun i l u => keep i l u
  refine ⟨nz,_,_,_,_,_,rfl,r,old.thenKeep (Keeps.thenKeep ?_ k (by omega)) le_rfl,p⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
