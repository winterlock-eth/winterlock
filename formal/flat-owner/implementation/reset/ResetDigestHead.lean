import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The reset commits to the signer group's current digest, epoch and write count. -/
def resetHeadSlot (s : Sevm) (w : Nat → Nat) := headSlot (w 0 % 2^64) (cdw s 4 / 2^64)

theorem digest_head {op role : Nat}
    (fork : CoveredFork s.benvStat.fork) (ht : cdw s 4 < 2^128)
    (room : Room M f (192+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 op :: Nat.toB256 1964 :: Nat.toB256 0 :: Nat.toB256 role ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0d1c_c13 (.done (.returned d))) :
    let w := sto b s.currentTarget
    let k := resetHeadSlot s w
    ∃ c m gas a, sto c s.currentTarget = w ∧ Room m (f+192) n ∧ Keeps M m f ∧
      mword m (f+96) = Nat.toB256 (w k) ∧ mword m (f+96+32) = Nat.toB256 (w (k+1) % 2^64) ∧
      mword m (f+96+64) = Nat.toB256 (w (k+1) / 2^64 % 2^64) ∧
      SFunc.Run prog s (St c (Nat.toB256 (32+(f+192)) :: Nat.toB256 36 :: Nat.toB256 (f+96) ::
        Nat.toB256 2106 :: Nat.toB256 (cdw s 4) :: Nat.toB256 op :: Nat.toB256 1964 ::
        Nat.toB256 0 :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
        tag :: S) m gas) t_3313_c95 (.returned a) ∧
      SFunc.RunCut prog s [] a t_083a_c13 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 95) (by decide) rfl p
  onorm at a
  simp only [fp,scratch,mask64,List.set] at a
  onorm at a
  mem_simp at a
  onorm at a
  have low64 (a : Nat) : a % 2^256 % 2^64 = a % 2^64 := by omega
  simp only [Nat.reducePow] at low64
  simp only [Nat.add_comm 1,low64] at a
  mem_simp at a
  onorm at a
  refine ⟨_,_,_,_,?_,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,?_,?_,a,p⟩
  · funext slot
    simp only [sto_afterSload]
  · mem_simp
  · intro i l u
    unfold mword
    mem_simp
  all_goals unfold mword; mem_simp; rfl

end Blanc.Lift.FlatSafeOwner.Reset
