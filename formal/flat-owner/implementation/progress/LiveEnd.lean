import FlatV.LiveSurvival
import FlatV.LiveManager
import FlatV.LiveCommit

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {δ : Nat} {s : Sevm} {b : Devm} {a f n G group : Nat} {M : Mem} {S : List B256}

/-- The final manager call is constructed from pre-state reads. In
particular, the chosen manager must be outside the retired group. -/
theorem survivor {slot : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : 96 ≤ M.size) (near : f ≤ M.size+32) (high : f+1152 ≤ 65536)
    (al : M.size%32=0) (fits : M.size < 2^256) (af : (f+δ)%32=0) (small : δ<32)
    (mgr : CanManage s b a) (sep : Untouched s b a slot) : CheckAfter s b M f n a slot := by
  intro c N g tag T effect code _ sz space stack gas
  obtain ⟨u,m,h,cost,_,sm,mem,_,run⟩ :=
    manager (G := g) (tag := tag) (S := T) fork space (by omega) (by omega) (by omega)
      (by omega) (by omega) af small (mgr.survives sep effect code) (by omega) gas
  rw [sz] at sm
  exact ⟨u,m,h,cost,by omega,by omega,mem.wf,mem.free,run⟩

theorem commit_survives {l ptr z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (size : 96 ≤ M.size) (near : f ≤ M.size+32)
    (high : f+1152 ≤ 65536) (al : M.size%32=0) (fits : M.size < 2^256) (af : (f+δ)%32=0) (small : δ<32)
    (stack : S.length ≤ 10) (gas : 160000 ≤ G) (hg : group < 2^64)
    (nonwrap : epochOf s b (headSlot (sto b s.currentTarget 0 % 2^64) group) + 1 < 2^64)
    (mgr : CanManage s b a)
    (sep : Untouched s b a (headSlot (sto b s.currentTarget 0 % 2^64) group)) :
    ∃ (u : Devm) (m : Mem) (g : Nat), G ≤ g+160000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 a :: l :: ptr :: Nat.toB256 group :: z :: t :: S)
        M G) t_1202_c59 (.returned (St u S m g)) :=
  commit fork write room size near high al stack gas hg nonwrap
    (survivor fork size near high al fits af small mgr sep)

end Blanc.Lift.FlatSafeOwner.Live
