import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The edit commits to the target group's current digest, epoch and write count. -/
def editHeadSlot (s : Sevm) (w : Nat → Nat) := headSlot (w 0 % 2^64) (cdw s 36 / 2^64)

theorem digest_head {op role : Nat}
    (fork : CoveredFork s.benvStat.fork) (ht : cdw s 36 < 2^128)
    (room : Room M f (192+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 op :: Nat.toB256 4797 :: Nat.toB256 0 :: Nat.toB256 role ::
      Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_121f_c18 (.done (.returned d))) :
    let w := sto b s.currentTarget
    let k := editHeadSlot s w
    ∃ c m gas, sto c s.currentTarget = w ∧ Room m (f+192) n ∧ Keeps M m f ∧
      mword m (f+96) = Nat.toB256 (w k) ∧ mword m (f+96+32) = Nat.toB256 (w (k+1) % 2^64) ∧
      mword m (f+96+64) = Nat.toB256 (w (k+1) / 2^64 % 2^64) ∧
      SFunc.RunCut prog s [] (St c (Nat.toB256 (f+96) :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) ::
        Nat.toB256 op :: Nat.toB256 4797 :: Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) m gas) t_12aa_c102 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp,scratch,mask64,Nat.and_comm 340282366920938463463374607431768211455,and128,List.set] at p
  onorm at p
  mem_simp at p
  onorm at p
  have low64 (a : Nat) : a % 2^256 % 2^64 = a % 2^64 := by omega
  simp only [Nat.reducePow] at low64
  simp only [Nat.add_comm 1,low64] at p
  refine ⟨_,_,_,?_,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,?_,?_,p⟩
  · funext slot
    simp only [sto_afterSload]
  · mem_simp
  · intro i l u
    unfold mword
    mem_simp
  all_goals unfold mword; mem_simp; rfl

end Blanc.Lift.FlatSafeOwner.Edit
