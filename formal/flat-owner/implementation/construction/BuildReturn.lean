import FlatV.BuildSteps
import FlatV.InitCheck

/-! # The runtime image and the frame's return, walked forward

`build_return` (0x14f): the 77-byte `FlatProxy` runtime (the implementation
and the key in the code) at 0xe40, then `RETURN`; 179 gas, no memory growth. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}

/-- A halted outcome with at least `n` gas left. -/
def Funded (n : Nat) (o : Outcome) : Prop :=
  ∃ raw, o = .halted raw ∧ n ≤ raw.gasLeft

theorem Funded.mono {n n' : Nat} {o : Outcome} (h : n ≤ n') (f : Funded n' o) : Funded n o :=
  let ⟨raw, e, le⟩ := f
  ⟨raw, e, by omega⟩

/-- The runtime image (`FlatProxy`'s 77 bytes: the implementation and the
key in the code) and the frame's return; no memory growth. -/
theorem build_return (fork : CoveredFork s.benvStat.fork) (sz : M.size = 3808) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 3616) {x y : B256} :
    Reaches prog s (St b [x, y] M (G + 179)) t_014f_c12 (Funded G) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 2
  frs 64 3808 (Nat.toB256 3616) (by mvalh fp)
  rwalk 6
  fws 3648 3808 3808 3
  rwalk 14
  fws 3658 3808 3808 3
  rwalk 6
  fws 3678 3808 3808 3
  rwalk 5
  fws 3693 3808 3808 3
  rwalk 5
  frs 64 3808 (Nat.toB256 3616) (by mvalh fp)
  rwalk 6
  fws 3616 3808 3808 3
  rwalk 2
  fws 64 3808 3808 3
  rwalk 3
  frs 3616 3808 (Nat.toB256 77) (by mval)
  rwalk 3
  refine ⟨_,⟨_,rfl,le_rfl⟩,rx_return ?_ rfl⟩
  rw [St.extCost_eq sz]
  rfl

end Blanc.Lift.Init.Member
