import FlatV.EditLocate
import FlatV.EditEnc
import FlatV.EditFact

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f : Nat} {tag : B256} {S : List B256}

/-- The field writer receives the exact nonzero registration stamp. -/
theorem register {domain hp extra authority prior oldRoot ptr target digest epoch count : Nat} {zero : B256}
    (room : Room M f (768+managerSpace))
    (size : target < 2^128) (outside : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 domain :: zero :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G)
      t_209f_c143 (.done (.returned d))) :
    let ctx := contextHash domain target digest epoch count
    let hash := bindHash prior ctx authority extra
    hash ≠ 0 ∧ ∃ c m g y, c.getStor = b.getStor ∧ c.logs = b.logs ∧ Room m (f+480) (288+managerSpace) ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 hash :: y :: Nat.toB256 ctx :: Nat.toB256 hp :: Nat.toB256 extra ::
        Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g)
        t_20f0_c143 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 152) (by decide) rfl p
  have head' : HeadAt (M.read 64 32).2 hp digest epoch count :=
    ⟨head.digestWord,head.epochWord,head.countWord⟩
  obtain ⟨m,_,rfl,⟨wf',fp',_,_⟩,keep,word⟩ := linkEncoding (M := (M.read 64 32).2) (n := 576+managerSpace) (f := f) (domain := domain)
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
  have result := stamp (n := 288+managerSpace) (f := f+288)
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
  refine ⟨nz,_,_,_,_,rfl,rfl,r,old.thenKeep (Keeps.thenKeep ?_ k (by omega)) le_rfl,p⟩
  intro i l u
  unfold mword
  mem_simp

/-- The registration helper computes the stamp and writes the row before
emitting Installed and Written. The opening in the first log consists
of the three words used by bindHash followed by the execution height. -/
theorem registrationLogs {domain hp extra authority prior oldRoot ptr target digest epoch count : Nat}
    {fields : Nat → Nat} {zero j : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (768+managerSpace))
    (size : target < 2^128) (lower : 128 ≤ hp) (outside : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (lo : 128 ≤ ptr) (hi : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ i, fields i < 2^256)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 domain :: zero :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: j :: S) M G)
      t_209f_c143 (.done (.returned d))) :
    let ctx := contextHash domain target digest epoch count
    let stamp := bindHash prior ctx authority extra
    stamp ≠ 0 ∧ DatedFields s b d target fields stamp epoch oldRoot ∧
      Space d.memory managerSpace ∧
      d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) (Nat.toB256 prior) (Nat.toB256 ctx)
        (Nat.toB256 authority) (Nat.toB256 extra),
        writtenLog s (Nat.toB256 target) (Nat.toB256 stamp) (toU8 (fieldBytes fields))] := by
  obtain ⟨nz,c,m,g,y,same,logs,space,keep,run⟩ := register room size outside head he hc p
  have epochAt : mword m (hp+32) = Nat.toB256 epoch :=
    (keep _ (by omega) (by omega)).trans head.epochWord
  obtain ⟨⟨z,stored,date⟩,left,events⟩ := installLogged fork space lo (by omega) size
    (key.transport keep lo hi) fits bounds (Hk_lt _) lower (by omega) epochAt he run
  rw [logs] at events
  refine ⟨nz,⟨z,⟨stored.key,stored.stamp,?_,stored.epoch,?_⟩,date⟩,left,events⟩
  · rw [stored.era,sto_of_stor (congrFun same)]
  · intro i ne
    rw [stored.other i ne,sto_of_stor (congrFun same)]

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.registrationLogs
