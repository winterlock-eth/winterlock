import FlatV.EditDefs

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G k ptr : Nat}

private theorem eventSame (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] b events (.done (.returned d))) : d.getStor = b.getStor := by
  obtain ⟨t,h,path⟩ := Routes.trace fork (by decide +kernel : Routes.safe events = true) p.uncut
  rw [show Routes.scan events = [[]] by decide +kernel] at h
  simp only [List.mem_singleton] at h
  subst t
  exact path.readOnly (by decide)

private theorem other (s : Sevm) (b : Devm) (x : B256) {j k : Nat}
    (ne : j%2^256 ≠ k%2^256) :
    sto (afterSstore s b (Nat.toB256 k) x) s.currentTarget j = sto b s.currentTarget j := by
  rw [← toB256_toNat x,sto_afterSstore,ite_eq_right ne]

theorem metadataSame {a : B256} (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 k :: Nat.toB256 ptr :: Nat.toB256 k :: a :: S) M G)
      metadata (.done (.returned d))) :
    ∀ i, i ≤ 2 → sto d s.currentTarget (k+i) = sto b s.currentTarget (k+i) := by
  have hS := fork.shanghaiOnwards
  walk 62 at p
  onorm at p
  have same := eventSame fork p
  intro i hi
  rw [sto_of_stor (congrFun same)]
  have n3 : (k+i)%2^256 ≠ (3+k)%2^256 := by omega
  have n4 : (k+i)%2^256 ≠ (4+k)%2^256 := by omega
  rw [sto_St,other _ _ _ n4,sto_afterSload,other _ _ _ n4,sto_afterSload,other _ _ _ n3]

end Blanc.Lift.FlatSafeOwner.Edit
