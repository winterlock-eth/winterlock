import FlatV.BuildHash

/-! # The announce function after `_genesis`, walked forward

`build_written` (0x321): the `Installed` event, the root key at 0xd60 and its
encoding at 0xe20, the `Written` event and the return; 6,321 gas.
`build_configured` (0x278): the `Reset` and `Configured` events and the bootstrap
fact, then the tail; 9,670 gas. Neither branches on a value: the event
topics and data are left as computed. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {d : B256} {S : List B256}

theorem build_written (fork : CoveredFork s.benvStat.fork) (static : s.isStatic = false) (len : S.length ≤ 940)
    (sz : M.size = 3232) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3232)
    (h896 : mword M 896 = Nat.toB256 Flat.Storage.lsfId) {pk : Nat} (h928 : mword M 928 = Nat.toB256 pk)
    {a1 a2 a3 a4 a5 a6 a7 a8 p wl wp w384 : B256} (hp : p = Nat.toB256 832) :
    Reaches prog s (St b (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: p :: wl :: wp :: w384 :: d :: S) M
      (G + 6321)) t_0321_c3 (Done G S) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  subst hp
  rwalk 3
  frs 64 3232 (Nat.toB256 3232) (by mvalh fp)
  rwalk 2
  fws 3232 3232 3264 7
  rwalk 6
  fws 3264 3264 3296 6
  rwalk 4
  fws 3296 3296 3328 7
  fby rx_timestamp (by wroom)
  rwalk 3
  fws 3328 3328 3360 6
  rwalk 3
  frs 64 3360 (Nat.toB256 3232) (by mvalh fp)
  rwalk 4
  fby rx_log3In (i' := 3232) (sz' := 128) (n := 3360) (c := 2524) static rfl rfl sz (by decide) (by decide)
    (by decide)
  rwalk 7
  frs 64 3360 (Nat.toB256 3232) (by mvalh fp)
  rwalk 4
  fws 64 3360 3360 3
  rwalk 3
  fws 3232 3360 3360 3
  rwalk 5
  fws 3264 3360 3360 3
  rwalk 5
  fws 3296 3360 3360 3
  rwalk 5
  fws 3328 3360 3360 3
  rwalk 5
  fws 3360 3360 3392 6
  rwalk 6
  fws 3392 3392 3424 7
  rwalk 3
  frs 64 3424 (Nat.toB256 3424) (by mval)
  rwalk 4
  fws 64 3424 3424 3
  rwalk 3
  frs 896 3424 (Nat.toB256 Flat.Storage.lsfId) (by mvalh h896)
  rwalk 1
  fws 3424 3424 3456 6
  rwalk 4
  frs 928 3456 (Nat.toB256 pk) (by mvalh h928)
  rwalk 3
  fws 3456 3456 3488 7
  rwalk 6
  fws 3488 3488 3520 6
  rwalk 5
  fws 3520 3520 3552 7
  rwalk 3
  fws 3552 3552 3584 6
  rwalk 4
  fws 3584 3584 3616 6
  rwalk 1
  fby rx_jump rfl
  rwalk 2
  frs 64 3616 (Nat.toB256 3616) (by mval)
  rwalk 4
  refine Reaches.callRunS (by stk) rfl (build_key fork (by blen) sz)
    fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨m1,g1,rfl,wf1,below1,-⟩ := keyEncode (pos := 3616) (key := 3424)
    (profile := Flat.Storage.lsfId) (material := pk) (by mem_disch) (by omega) (by omega)
    (by unfold mword; mval) (by unfold mword; mval) (by unfold mword; mval)
    (by unfold mword; mval) (by unfold mword; mval) (by unfold mword; mval) run
  change g1 = _ at gas
  subst gas
  change m1.size = 3808 at sz
  have fp1 : mword m1 64 = Nat.toB256 3616 := by
    rw [below1 64 (by omega)]; unfold mword; mval
  rwalk 2
  frs 64 3808 (Nat.toB256 3616) (by mvalh fp1)
  rwalk 4
  fby rx_log3In (i' := 3616) (sz' := 192) (n := 3808) (c := 3036) static rfl rfl sz (by decide) (by decide)
    (by decide)
  rwalk 7
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,rfl,_,_,_,rfl,le_rfl,sz,wf1,fp1⟩

theorem build_configured (fork : CoveredFork s.benvStat.fork) (static : s.isStatic = false) (len : S.length ≤ 940)
    (sz : M.size = 3104) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3104)
    (h896 : mword M 896 = Nat.toB256 Flat.Storage.lsfId) {pk : Nat} (h928 : mword M 928 = Nat.toB256 pk)
    {a1 a2 a3 a4 a5 a6 a7 p wl wp w384 : B256} (hp : p = Nat.toB256 832) :
    Reaches prog s (St b (a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: p :: wl :: wp :: w384 :: d :: S) M
      (G + 9670)) t_0278_c3 (Done G S) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  subst hp
  rwalk 12
  frs 64 3104 (Nat.toB256 3104) (by mvalh fp)
  rwalk 1
  frs 64 3104 (Nat.toB256 3104) (by mvalh fp)
  rwalk 4
  fby rx_log3In (i' := 3104) (sz' := 0) (n := 3104) (c := 1500) static rfl rfl sz (by decide) (by decide)
    (by decide)
  rwalk 4
  frs 896 3104 (Nat.toB256 Flat.Storage.lsfId) (by mvalh h896)
  rwalk 1
  frs 64 3104 (Nat.toB256 3104) (by mvalh fp)
  rwalk 2
  fws 3104 3104 3136 6
  rwalk 5
  frs 64 3136 (Nat.toB256 3104) (by mvalh fp)
  rwalk 4
  fby rx_log2In (i' := 3104) (sz' := 32) (n := 3136) (c := 1381) static rfl rfl sz (by decide) (by decide)
    (by decide)
  rwalk 11
  frs 896 3136 (Nat.toB256 Flat.Storage.lsfId) (by mvalh h896)
  rwalk 5
  refine Reaches.callRunS (by stk) rfl (build_fact_configured fork (by blen) sz (by mem_disch) (by unfold mword; mvalh fp))
    fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨-,m1,g1,rfl,⟨wf1,fp1,-,-⟩,k1⟩ := fact (f := 3104) (n := 0)
    ⟨by mem_disch,by mvalh fp,by omega,by omega⟩ run
  change g1 = _ at gas
  subst gas
  change m1.size = 3232 at sz
  have h896' : mword m1 896 = Nat.toB256 Flat.Storage.lsfId := by
    rw [k1 896 (by omega) (by omega)]; unfold mword; mvalh h896
  have h928' : mword m1 928 = Nat.toB256 pk := by
    rw [k1 928 (by omega) (by omega)]; unfold mword; mvalh h928
  exact build_written fork static (by blen) sz wf1 fp1 h896' h928' rfl

end Blanc.Lift.Init.Member
