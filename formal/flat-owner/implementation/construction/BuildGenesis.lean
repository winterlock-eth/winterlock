import FlatV.BuildHash

/-! # `_genesis(material)`, walked forward

Entry 15 from the free pointer 0x3c0: era 1's plan, the bootstrap write's
encoding and head, the signing domain, the registration context, the
bootstrap fact and row 0's stamp; 3,049 gas, memory 960 → 3104 bytes. Each
callee is walked by its lemma in `BuildHash`; what it returned (the plan,
the domain, the fact) is read off its run by the backward lemma of
`InitGenesis` / `InitHash`, which also says the memory below the free
pointer is kept. The stamp's nonzero check is the one premise. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem build_register (fork : CoveredFork s.benvStat.fork) (code : Constant s) (len : S.length ≤ 960)
    (sz : M.size = 960) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 960) {pk : Nat}
    (root : stampWord s pk ≠ 0) :
    Reaches prog s (St b (Nat.toB256 pk :: tag :: S) M (G + 3049)) t_0563_c15 (Back G 3104) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  have nz : Nat.toB256 (stampWord s pk) ≠ 0 := by
    rw [Ne, toB256_eq_zero_iff, Nat.mod_eq_of_lt (by unfold stampWord bindHash; exact Hk_lt _)]
    exact root
  -- the plan struct at 0x3c0, era 1 and row 0, the profile through scratch word 0
  rwalk 3
  frs 64 960 (Nat.toB256 960) (by mvalh fp)
  rwalk 4
  fws 64 960 960 3
  rwalk 3
  fws 960 960 992 6
  rwalk 5
  fws 992 992 1024 7
  rwalk 5
  fws 1024 1024 1056 6
  rwalk 2
  frs 64 1056 (Nat.toB256 1056) (by mval)
  rwalk 4
  fws 64 1056 1056 3
  rwalk 2
  fws 1056 1056 1088 6
  rwalk 6
  fws 1088 1088 1120 6
  rwalk 9
  frr 0 1120
  rwalk 3
  fcc 0 2849 32 1120 1120 6
  rw [show s.code.sliceD 2849 32 (Linst.toUInt8 .stop) = _ from code] at sz ⊢
  rwalk 1
  frs 0 1120 (Nat.toB256 Flat.Storage.lsfId) (by mval)
  rwalk 2
  fws 0 1120 1120 3
  rwalk 1
  fby rx_jump rfl
  rwalk 2
  fws 1120 1120 1152 6
  rwalk 4
  fws 1152 1152 1184 6
  rwalk 5
  refine Reaches.callRunS (by stk) rfl (build_plan (pk := pk) fork code
    (by blen) sz (by mem_disch) (by unfold mword; mval))
    fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨m1,g1,rfl,⟨wf1,fp1,-,-⟩,k1⟩ := genesisPlan (f := 1184) (n := 0) code
    ⟨by mem_disch,by mval,by omega,by omega⟩ run
  change g1 = _ at gas
  subst gas
  change m1.size = 1472 at sz
  have fp1 : mword m1 64 = Nat.toB256 1472 := fp1
  have h1120 : mword m1 1120 = Nat.toB256 Flat.Storage.lsfId := by
    rw [k1 1120 (by omega) (by omega)]; unfold mword; mval
  have h1152 : mword m1 1152 = Nat.toB256 pk := by
    rw [k1 1152 (by omega) (by omega)]; unfold mword; mval
  -- the bootstrap write's key at 0x6e0 and its encoding at 0x7c0
  rwalk 3
  frs 64 1472 (Nat.toB256 1472) (by mvalh fp1)
  rwalk 4
  fws 64 1472 1472 3
  rwalk 7
  fws 1568 1472 1600 15
  rwalk 6
  fws 1600 1600 1632 7
  rwalk 6
  fws 1632 1632 1664 6
  rwalk 6
  fws 1664 1664 1696 6
  rwalk 5
  fws 1696 1696 1728 6
  rwalk 5
  fws 1728 1728 1760 6
  rwalk 1
  frs 64 1760 (Nat.toB256 1760) (by mval)
  rwalk 4
  fws 64 1760 1760 3
  rwalk 3
  frs 1120 1760 (Nat.toB256 Flat.Storage.lsfId) (by mvalh h1120)
  rwalk 1
  fws 1760 1760 1792 7
  rwalk 3
  frs 1152 1792 (Nat.toB256 pk) (by mvalh h1152)
  rwalk 7
  fws 1792 1792 1824 6
  rwalk 5
  fws 1824 1824 1856 6
  rwalk 5
  fws 1856 1856 1888 6
  rwalk 5
  fws 1888 1888 1920 7
  rwalk 4
  fws 1920 1920 1952 6
  rwalk 1
  frs 64 1952 (Nat.toB256 1952) (by mval)
  rwalk 20
  refine Reaches.callRunS (by stk) rfl (build_write fork (by blen) sz) fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨m2,g2,rfl,wf2,below2,enc⟩ := writeEncode (pos := 1984) (key := 1760)
    (profile := Flat.Storage.lsfId) (material := pk) (by mem_disch) (by omega) (by omega)
    (by unfold mword; mval) (by unfold mword; mval) (by unfold mword; mval)
    (by unfold mword; mval) (by unfold mword; mval) (by unfold mword; mval) run
  change g2 = _ at gas
  subst gas
  change m2.size = 2336 at sz
  have fp2 : mword m2 64 = Nat.toB256 1952 := by
    rw [below2 64 (by omega)]; unfold mword; mval
  have h1120 : mword m2 1120 = Nat.toB256 Flat.Storage.lsfId := by
    rw [below2 1120 (by omega)]; unfold mword; mvalh h1120
  -- the head after the write (0x5c0), epoch 0 and one write
  rwalk 3
  frs 64 2336 (Nat.toB256 1952) (by mvalh fp2)
  rwalk 7
  fws 1952 2336 2336 3
  rwalk 2
  fws 64 2336 2336 3
  rwalk 1
  frs 1952 2336 (Nat.toB256 352) (by mval)
  rwalk 4
  fks 1984 352 2336 96 (Nat.toB256 (headWord pk)) (by
    simp (disch := mem_disch) only [read_write_disj]
    rw [enc, keccak_eq, kec_toU8]
    rfl)
  rwalk 1
  fws 1472 2336 2336 3
  rwalk 7
  fws 1504 2336 2336 3
  rwalk 3
  fws 1536 2336 2336 3
  rwalk 5
  refine Reaches.callRunS (by stk) rfl (build_register_domain fork (by blen) sz
    (by mem_disch) (by unfold mword; mval)) fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨m3,g3,rfl,⟨wf3,fp3,-,-⟩,k3⟩ := domain (f := 2336) (n := 0) fork
    ⟨by mem_disch,by mval,by omega,by omega⟩ run
  change g3 = _ at gas
  subst gas
  change m3.size = 2496 at sz
  have fp3 : mword m3 64 = Nat.toB256 2496 := fp3
  have h1120 : mword m3 1120 = Nat.toB256 Flat.Storage.lsfId := by
    rw [k3 1120 (by omega) (by omega)]; unfold mword; mvalh h1120
  have h1472 : mword m3 1472 = Nat.toB256 (headWord pk) := by
    rw [k3 1472 (by omega) (by omega)]; unfold mword; mval
  have h1504 : mword m3 1504 = Nat.toB256 0 := by
    rw [k3 1504 (by omega) (by omega)]; unfold mword; mval
  have h1536 : mword m3 1536 = Nat.toB256 1 := by
    rw [k3 1536 (by omega) (by omega)]; unfold mword; mval
  -- the registration context at 0x9e0 and the link at 0xa80
  rwalk 3
  frs 64 2496 (Nat.toB256 2496) (by mvalh fp3)
  rwalk 7
  fws 2528 2496 2560 10
  rwalk 4
  fws 2560 2560 2592 6
  rwalk 1
  frs 1472 2592 (Nat.toB256 (headWord pk)) (by mvalh h1472)
  rwalk 3
  fws 2592 2592 2624 7
  rwalk 3
  frs 1504 2624 (Nat.toB256 0) (by mvalh h1504)
  rwalk 11
  fws 2624 2624 2656 6
  rwalk 3
  frs 1536 2656 (Nat.toB256 1) (by mvalh h1536)
  rwalk 4
  fws 2656 2656 2688 6
  rwalk 3
  frs 64 2688 (Nat.toB256 2496) (by mvalh fp3)
  rwalk 6
  fws 2496 2688 2688 3
  rwalk 2
  fws 64 2688 2688 3
  rwalk 1
  frs 2496 2688 (Nat.toB256 160) (by mval)
  rwalk 3
  have e1 : (Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1] &&& Nat.toB256 0) =
      Nat.toB256 0 := by decide
  have e2 : (Nat.toB256 1 &&& Bytes.toB256 [1] <<< (Bytes.toB256 [64]).toNat - Bytes.toB256 [1]) =
      Nat.toB256 1 := by decide
  fks 2528 160 2688 60 (Nat.toB256 (contextWord s pk)) (by
    simp (disch := mem_disch) only [FlatSafeOwner.read160, read_write_word, read_write_disj, Nat.reduceAdd,
      zero_b256, e1, e2]
    rw [keccak_eq]
    simp only [← toU8_append, kec_toU8, ← List.append_assoc, contextWord])
  rwalk 7
  frs 64 2688 (Nat.toB256 2688) (by mval)
  rwalk 4
  fws 64 2688 2688 3
  rwalk 3
  fws 2688 2688 2720 7
  rwalk 7
  frs 1120 2720 (Nat.toB256 Flat.Storage.lsfId) (by mvalh h1120)
  rwalk 5
  refine Reaches.callRunS (by stk) rfl (build_fact fork (by blen) sz
    (by mem_disch) (by unfold mword; mval)) fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨-,m4,g4,rfl,⟨wf4,fp4,-,-⟩,k4⟩ := fact (f := 2784) (n := 0)
    ⟨by mem_disch,by mval,by omega,by omega⟩ run
  change g4 = _ at gas
  subst gas
  change m4.size = 2912 at sz
  have fp4 : mword m4 64 = Nat.toB256 2912 := fp4
  have h2688 : mword m4 2688 = Nat.toB256 (contextWord s pk) := by
    rw [k4 2688 (by omega) (by omega)]; unfold mword; mval
  -- the link's authority and extra, then the stamp
  rwalk 2
  fws 2720 2912 2912 3
  rwalk 5
  fws 2752 2912 2912 3
  rwalk 1
  refine Reaches.callRunS (by stk) rfl (build_register_link (context := contextWord s pk)
    (authority := factHash 0 Flat.Storage.lsfId) fork (by blen) sz
    (by mem_disch) (by unfold mword; mvalh fp4) (by unfold mword; mvalh h2688) (by unfold mword; mval)
    (by unfold mword; mval) nz) fun D ⟨gas,sz⟩ run => ?_
  obtain ⟨-,m5,g5,rfl,-,-⟩ := bind (f := 2912) (n := 0) (j := 2688) (prior := 0)
    (context := contextWord s pk) (authority := factHash 0 Flat.Storage.lsfId) (extra := 0)
    ⟨by mem_disch,by mvalh fp4,by omega,by omega⟩ (by omega)
    (by unfold mword; mvalh h2688) (by unfold mword; mval) (by unfold mword; mval) run
  change g5 = _ at gas
  subst gas
  change m5.size = 3104 at sz
  rwalk 9
  exact ⟨_,back_ret sz,rx_ret⟩

end Blanc.Lift.Init.Member
