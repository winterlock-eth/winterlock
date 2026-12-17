import FlatV.BuildLeaf
import FlatV.BuildStore

/-! # The announce function, walked forward

Entry 19 from the descriptor at 0x180: the built-in profile's ID, the
profile check (the ID against the code constant, reusable), the presence
check of the verifier (its code hash pinned, at most 2,600 gas for the
account access), the nonzero key, the keep call, then `build_store`. At most
38,503 gas: 13,803 exact and at most 2,600 + 2,100 + 20,000 for the account,
slot 0's read and its write. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps extHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {d : B256} {S : List B256}

theorem build_announce (fork : CoveredFork s.benvStat.fork) (code : Constant s) (static : s.isStatic = false)
    (len : S.length ≤ 900) (sz : M.size = 576) (first : First M) {pk : Nat}
    (material : Nat.toB256 pk ≠ 0) (root : stampWord s pk ≠ 0)
    (pin : extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash) :
    Reaches prog s (St b (Nat.toB256 pk :: Nat.toB256 384 :: d :: S) M (G + 38503)) t_01b6_c19 (Done G S) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 5
  refine Reaches.callRunS (by stk) rfl (build_hash fork (by blen) first sz)
    fun D h run => ?_
  obtain ⟨m1,eq,sz⟩ := h
  subst eq
  obtain ⟨x,m1',g1',e1,⟨wf1,fp1,-,-⟩,k1⟩ := profileId (n := 0) ⟨first.wf,first.free,by omega,by omega⟩ run
  obtain rfl := St.mem_eq e1
  have fp1 : mword m1 64 = Nat.toB256 832 := fp1
  have h448 : mword m1 448 = Nat.toB256 verifier := by
    rw [k1 448 (by omega) (by omega)]; exact first.dependency
  have h480 : mword m1 480 = Nat.toB256 verifierHash := by
    rw [k1 480 (by omega) (by omega)]; exact first.dependencyRuntime
  have h544 : mword m1 544 = Nat.toB256 0 := by
    rw [k1 544 (by omega) (by omega)]; exact first.oneTime
  -- the profile check: the ID against the code constant, then reusable
  rwalk 4
  frr 0 832
  rwalk 3
  fcc 0 2849 32 832 832 6
  rw [show s.code.sliceD 2849 32 (Linst.toUInt8 .stop) = _ from code] at sz ⊢
  rwalk 1
  frs 0 832 (Nat.toB256 Flat.Storage.lsfId) (by mval)
  rwalk 2
  fws 0 832 832 3
  rwalk 5
  fby rx_btz (by decide)
  rwalk 4
  frs 544 832 (Nat.toB256 0) (by mvalh h544)
  rwalk 3
  fby rx_btz (by decide)
  rwalk 5
  -- the verifier's presence, its account access at most 2,600
  refine Reaches.callBoundS (B := 2762) (by stk) rfl
    (by have := FlatSafeOwner.Live.access_le b (Nat.toB256 verifier).toAdr; omega) (by omega)
    (fun X => build_presence fork (by blen) sz (by unfold mword; mvalh h448) (by unfold mword; mvalh h480) pin)
    fun X l2 u2 => ?_
  refine Reaches.pay 35180 (by omega) fun g e => ?_
  rwalk 5
  fby rx_btz (by decide)
  rwalk 6
  fby rx_bs (fun z => material (eqCheck_ne_zero (eqCheck_eq_zero z)))
  rwalk 5
  refine Reaches.callExactS (by stk) rfl (build_keep fork (by blen)) ?_
  exact (build_store fork code static (by blen) sz (by mem_disch) (by unfold mword; mvalh fp1) root).mono
    fun _ h => Done.mono (by omega) h

end Blanc.Lift.Init.Member
