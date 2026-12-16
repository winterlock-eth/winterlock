import FlatV.ConfigDigest

/-! `if (status[id].retired) revert Inactive();` in `configure`: the profile's status
word, read through the scratch hash, has a zero retirement byte. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

/-- The ID of the submitted profile. -/
def targetId (s : Sevm) : Nat := profileHash (proposed s)

theorem targetId_lt (s : Sevm) : targetId s < 2^256 := Hk_lt _

theorem gate {id : Nat} {zero : B256} (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: zero :: S) M G) t_049d_c107
      (.done (.returned d))) :
    sto b s.currentTarget (mapSlot id 5) / 2^64 % 256 = 0 ∧
      ∃ a m g, a.state = b.state ∧ a.logs = b.logs ∧ Scratch M m ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 id :: S) m g) t_04f4_c107 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have p := p0
  ow at p
  onorm at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch] at p
  simp only [mask8] at p
  have sc := scratch_hash wf (Nat.toB256 id) (Nat.toB256 5)
  have ret := sto_lt b s.currentTarget (mapSlot id 5)
  obr p with h
  onorm at h
  simp only [Nat.reducePow] at h ret ⊢
  refine ⟨by omega,_,_,_,loadState _ _ _,afterSload_logs _ _ _,sc,p⟩

end Blanc.Lift.FlatSafeOwner.Config
