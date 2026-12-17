import FlatV.BuildAnnounce
import FlatV.BuildReturn
import FlatV.InitArgs

/-! # The constructor body after the decoder, walked forward

`build_check` (0x2e): the implementation's code hash against the pinned
runtime hash (at most 2,600 gas for the account access), the built-in
profile's descriptor at 0x180, the announce function, then `build_return`.
At most 41,641 gas. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps extHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}

/-- The deployment checks of the constructor and everything after them. -/
theorem build_check (fork : CoveredFork s.benvStat.fork) (code : Constant s) (static : s.isStatic = false)
    (sz : M.size = 192) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 192) {pk : Nat}
    (implementation : extHash b FlatProxy.implementation.toAdr = Nat.toB256 runtimeHash)
    (pin : extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash)
    (material : Nat.toB256 pk ≠ 0) (root : stampWord s pk ≠ 0) :
    Reaches prog s (St b [Nat.toB256 pk, FlatProxy.implementation] M (G + 41641)) t_002e_c0 (Funded G) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 8
  refine Reaches.codehash fork (by blen) (by omega) fun X l u => ?_
  have masked : (FlatProxy.implementation &&& Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat - Bytes.toB256 [1]) =
      FlatProxy.implementation := by decide +kernel
  rw [masked, implementation]
  refine Reaches.pay 39019 (by omega) fun g e => ?_
  rwalk 3
  fby rx_bs (by decide)
  rwalk 5
  frs 64 192 (Nat.toB256 192) (by mvalh fp)
  rwalk 4
  fws 64 192 192 3
  rwalk 3
  fws 192 192 224 6
  rwalk 5
  fws 224 224 256 6
  rwalk 5
  fws 256 256 288 6
  rwalk 5
  fws 288 288 320 6
  rwalk 5
  fws 320 320 352 6
  rwalk 6
  fws 352 352 384 6
  rwalk 3
  frs 64 384 (Nat.toB256 384) (by mval)
  rwalk 4
  fws 64 384 384 3
  rwalk 2
  fws 384 384 416 6
  rwalk 4
  fws 416 416 448 6
  rwalk 7
  fws 448 448 480 6
  rwalk 4
  fws 480 480 512 6
  rwalk 6
  fws 512 512 544 6
  rwalk 3
  fws 544 544 576 6
  rwalk 1
  fby rx_jump rfl
  rwalk 3
  have pin' : extHash (temporalAccountAccessBase b FlatProxy.implementation.toAdr)
      (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash := by
    rw [FlatSafeOwner.hash_warm]; exact pin
  refine Reaches.callRunS (by stk) rfl (build_announce fork code static (by blen) sz
    ⟨by mem_disch, by unfold mword; mval, by unfold mword; mval, by unfold mword; mval,
      by unfold mword; mval, by unfold mword; mval, by unfold mword; mval, by unfold mword; mval⟩
    material root pin') fun D h _ => ?_
  obtain ⟨b',m,g',eq,le,sz,wf,fp⟩ := h
  subst eq
  refine Reaches.pay 179 (by omega) fun g3 e3 => ?_
  exact (build_return fork sz wf fp).mono fun _ h => Funded.mono (by omega) h

end Blanc.Lift.Init.Member
