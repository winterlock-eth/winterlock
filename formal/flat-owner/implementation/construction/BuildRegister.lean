import FlatV.InitStorage
import FlatV.BuildRegisterContext
import FlatV.BuildRegisterDomain

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

/-- At the first registration the new group has epoch zero and one write.
The constructor hashes that head together with the domain and bootstrap
authority, leaving the exact stamp on the row writer's stack. -/
theorem build_register (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2208) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2208)
    (head : mword M 2112 = Nat.toB256 (FlatSafeOwner.Init.digest p pk))
    (epoch : mword M 2144 = Nat.toB256 0) (count : mword M 2176 = Nat.toB256 1)
    (plan : words s b 1 = FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk))
    (pin : Pinned b) (nz : FlatSafeOwner.Init.stamp s p pk ≠ 0)
    (room : S.length ≤ 16) (gas : 6000 ≤ G)
    (rest : ∀ c (m : Mem) g x y, Pinned c → m.size = 2848 → Mem.Wf m →
      mword m 64 = Nat.toB256 2848 → G ≤ g+6000 →
      Reaches prog s (St c (Nat.toB256 (FlatSafeOwner.Init.stamp s p pk) :: x :: y ::
        Nat.toB256 2112 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) m g) t_05da_c19 P) :
    Reaches prog s (St b (Nat.toB256 2112 :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 (Edit.factHash 0 (profileHash p)) :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G) t_04eb_c17 P := by
  refine build_register_domain fork size wf fp plan pin (by wroom) (by omega) ?_
  intro c m g pinned sz well free keep budget
  refine build_register_context fork sz well free
    ((keep _ (by decide) (by decide)).trans head)
    ((keep _ (by decide) (by decide)).trans epoch)
    ((keep _ (by decide) (by decide)).trans count) nz room (by omega) ?_
  intro last h x y size' wf' fp' bound
  exact rest c last h x y pinned size' wf' fp' (by omega)

end Blanc.Lift.Init.Member
