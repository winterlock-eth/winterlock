import FlatV.BuildSteps
import FlatV.InitHash
import FlatV.InitGenesis

/-! Forward runs of the constructor's hashing helpers on the success path,
with their exact charges: `Registration.fact(Bootstrap, LEAN_SPHINCS_F)`
at its two call sites and `Registration.bind`. Each run reaches the
zero check of the registration library with a nonzero hash. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (mword Room Keeps)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {d : B256} {S : List B256}

theorem fact_ne : Nat.toB256 (factHash 0 Flat.Storage.lsfId) ≠ 0 := by decide +kernel

/-- The registration library's fact tag. -/
def factTag : Nat := 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e

/-- The fact encoding at 0xb00 (`_genesis`): memory 2720 → 2912 bytes, 108 gas. -/
theorem fact_body (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 2720)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2784) {p i r t : B256}
    (hp : p = Nat.toB256 2816) (hi : i = Nat.toB256 Flat.Storage.lsfId) (hr : r = Nat.toB256 0)
    (ht : t = Nat.toB256 factTag) :
    Reaches prog s (St b (p :: i :: r :: t :: d :: S) M (G + 108)) t_0aec_c23
      (fun o => ∃ D, o = .returned D ∧ ∃ v m, D = St b (v :: S) m G ∧ v = Nat.toB256 2912 ∧ m.size = 2912 ∧
        Mem.Wf m ∧ mword m 64 = Nat.toB256 2784 ∧
        Bytes.keccak (m.read 2816 96).1 = Nat.toB256 (factHash 0 Flat.Storage.lsfId)) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  subst hp hi hr ht
  rwalk 3
  fws 2816 2720 2848 16
  rwalk 7
  fby rx_bs (by decide)
  rwalk 7
  fws 2848 2848 2880 6
  rwalk 2
  fws 2880 2880 2912 7
  rwalk 3
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,rfl,_,_,rfl,by decide,sz,by mem_disch,by unfold mword; mvalh fp,by mem_simp; decide +kernel⟩

/-- `fact(Bootstrap, LEAN_SPHINCS_F)` from `_genesis`: free pointer 2784,
memory 2720 bytes; 308 gas. -/
theorem build_fact (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 980) (sz : M.size = 2720)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2784) :
    Reaches prog s (St b (Nat.toB256 Flat.Storage.lsfId :: Nat.toB256 0 :: d :: S) M (G + 308)) t_0732_c16
      (Back G 2912) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 6
  frs 64 2720 (Nat.toB256 2784) (by mvalh fp)
  rwalk 8
  refine Reaches.callRun rfl (fact_body fork (by simp only [List.length_cons]; omega) sz wf fp
    (by decide) rfl rfl (by decide)) fun D ⟨v,m,eq,hv,sz,wf,fp,hash⟩ _ => ?_
  subst eq hv
  rwalk 2
  frs 64 2912 (Nat.toB256 2784) (by mvalh fp)
  rwalk 6
  fws 2784 2912 2912 3
  rwalk 2
  fws 64 2912 2912 3
  rwalk 1
  frs 2784 2912 (Nat.toB256 96) (by mval)
  rwalk 3
  fks 2816 96 2912 48 (Nat.toB256 (factHash 0 Flat.Storage.lsfId)) (by mem_simp; exact hash)
  rwalk 8
  fby rx_branchTo_succ (j := 6) (neg_ne fact_ne) rfl
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

/-- The fact encoding at 0xc40 (the `Configured` event): memory 3136 → 3232 bytes, 98 gas. -/
theorem fact_body_configured (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 3136)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3104) {p i r t : B256}
    (hp : p = Nat.toB256 3136) (hi : i = Nat.toB256 Flat.Storage.lsfId) (hr : r = Nat.toB256 0)
    (ht : t = Nat.toB256 factTag) :
    Reaches prog s (St b (p :: i :: r :: t :: d :: S) M (G + 98)) t_0aec_c23
      (fun o => ∃ D, o = .returned D ∧ ∃ v m, D = St b (v :: S) m G ∧ v = Nat.toB256 3232 ∧ m.size = 3232 ∧
        Mem.Wf m ∧ mword m 64 = Nat.toB256 3104 ∧
        Bytes.keccak (m.read 3136 96).1 = Nat.toB256 (factHash 0 Flat.Storage.lsfId)) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  subst hp hi hr ht
  rwalk 3
  fws 3136 3136 3168 7
  rwalk 7
  fby rx_bs (by decide)
  rwalk 7
  fws 3168 3168 3200 6
  rwalk 2
  fws 3200 3200 3232 6
  rwalk 3
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,rfl,_,_,rfl,by decide,sz,by mem_disch,by unfold mword; mvalh fp,by mem_simp; decide +kernel⟩

/-- `fact(Bootstrap, LEAN_SPHINCS_F)` for the `Configured` event: free
pointer 3104, memory 3136 bytes; 298 gas. -/
theorem build_fact_configured (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 980) (sz : M.size = 3136)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3104) :
    Reaches prog s (St b (Nat.toB256 Flat.Storage.lsfId :: Nat.toB256 0 :: d :: S) M (G + 298)) t_0732_c16
      (Back G 3232) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 6
  frs 64 3136 (Nat.toB256 3104) (by mvalh fp)
  rwalk 8
  refine Reaches.callRun rfl (fact_body_configured fork (by simp only [List.length_cons]; omega) sz wf fp
    (by decide) rfl rfl (by decide)) fun D ⟨v,m,eq,hv,sz,wf,fp,hash⟩ _ => ?_
  subst eq hv
  rwalk 2
  frs 64 3232 (Nat.toB256 3104) (by mvalh fp)
  rwalk 6
  fws 3104 3232 3232 3
  rwalk 2
  fws 64 3232 3232 3
  rwalk 1
  frs 3104 3232 (Nat.toB256 96) (by mval)
  rwalk 3
  fks 3136 96 3232 48 (Nat.toB256 (factHash 0 Flat.Storage.lsfId)) (by mem_simp; exact hash)
  rwalk 8
  fby rx_branchTo_succ (j := 6) (neg_ne fact_ne) rfl
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

/-- `_genesisPlan(material)`: free pointer 1184 and memory 1184 → 1472
bytes; 424 gas. It copies `LEAN_SPHINCS_F` through scratch word 0. -/
theorem build_plan (fork : CoveredFork s.benvStat.fork) (code : Constant s) (len : S.length ≤ 1000)
    (sz : M.size = 1184) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1184) {pk : Nat} :
    Reaches prog s (St b (Nat.toB256 pk :: d :: S) M (G + 424)) t_089c_c26 (Back G 1472) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 3
  frs 64 1184 (Nat.toB256 1184) (by mvalh fp)
  rwalk 5
  fws 64 1184 1184 3
  rwalk 3
  fws 1184 1184 1216 6
  rwalk 7
  fws 1216 1216 1248 6
  rwalk 1
  frr 0 1248
  rwalk 3
  fcc 0 2849 32 1248 1248 6
  rw [show s.code.sliceD 2849 32 (Linst.toUInt8 .stop) = _ from code] at sz ⊢
  rwalk 1
  frs 0 1248 (Nat.toB256 Flat.Storage.lsfId) (by mval)
  rwalk 2
  fws 0 1248 1248 3
  rwalk 5
  fws 1248 1248 1280 7
  rwalk 6
  fws 1280 1280 1312 6
  rwalk 1
  frs 64 1312 (Nat.toB256 1312) (by mval)
  rwalk 6
  fws 1344 1312 1376 9
  rwalk 1
  frr 1216 1376
  rwalk 12
  fws 1376 1376 1408 6
  rwalk 1
  frr 1248 1408
  rwalk 6
  fws 1408 1408 1440 6
  frr 1280 1440
  rwalk 3
  fws 1440 1440 1472 7
  rwalk 4
  fby rx_jump rfl
  rwalk 2
  frs 64 1472 (Nat.toB256 1312) (by mval)
  rwalk 6
  fws 1312 1472 1472 3
  rwalk 2
  fws 64 1472 1472 3
  rwalk 1
  frs 1312 1472 (Nat.toB256 128) (by mval)
  rwalk 3
  fkr 1344 128 1472 54
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

/-- `_writeEncode(pos, key, ...)` of the bootstrap write at 0x7c0 from
the key at 0x6e0: memory 1952 → 2336 bytes; 419 gas. -/
theorem build_write (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 1952) :
    Reaches prog s (St b (Nat.toB256 1984 :: Nat.toB256 1760 :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 0 ::
      Nat.toB256 0 :: Nat.toB256 writeTag :: d :: S) M (G + 419)) t_0a52_c27 (Back G 2336) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 3
  fws 1984 1952 2016 9
  rwalk 5
  fws 2016 2016 2048 7
  rwalk 11
  fws 2048 2048 2080 6
  rwalk 5
  fws 2080 2080 2112 6
  rwalk 10
  fws 2112 2112 2144 6
  rwalk 9
  frr 1760 2144
  rwalk 1
  fws 2144 2144 2176 7
  rwalk 4
  frr 1792 2176
  rwalk 3
  fws 2176 2176 2208 6
  rwalk 4
  frr 1824 2208
  rwalk 9
  fws 2208 2208 2240 6
  rwalk 4
  frr 1856 2240
  rwalk 9
  fws 2240 2240 2272 6
  rwalk 4
  frr 1888 2272
  rwalk 10
  fws 2272 2272 2304 7
  rwalk 4
  frr 1920 2304
  rwalk 3
  fws 2304 2304 2336 6
  fby rx_jump rfl
  rwalk 10
  exact ⟨_,back_ret sz,rx_ret⟩

/-- `_keyEncode(pos, key)` of the root key at 0xe20 from the key at
0xd60: memory 3616 → 3808 bytes; 271 gas. -/
theorem build_key (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 3616) :
    Reaches prog s (St b (Nat.toB256 3616 :: Nat.toB256 3424 :: d :: S) M (G + 271)) t_09f7_c24
      (Back G 3808) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 8
  frr 3424 3616
  rwalk 1
  fws 3616 3616 3648 7
  rwalk 4
  frr 3456 3648
  rwalk 3
  fws 3648 3648 3680 6
  rwalk 4
  frr 3488 3680
  rwalk 9
  fws 3680 3680 3712 7
  rwalk 4
  frr 3520 3712
  rwalk 9
  fws 3712 3712 3744 6
  rwalk 4
  frr 3552 3744
  rwalk 10
  fws 3744 3744 3776 7
  rwalk 4
  frr 3584 3776
  rwalk 3
  fws 3776 3776 3808 6
  fby rx_jump rfl
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

/-- `_domain(plan)`: free pointer 2336, memory 2336 → 2496 bytes; 245 gas. -/
theorem build_register_domain (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 2336)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2336) {plan : Nat} :
    Reaches prog s (St b (Nat.toB256 plan :: d :: S) M (G + 245)) t_0903_c28 (Back G 2496) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  have chain := fork.rules_chainId
  rwalk 3
  frs 64 2336 (Nat.toB256 2336) (by mvalh fp)
  rwalk 4
  fws 2368 2336 2400 9
  rwalk 7
  fws 2400 2400 2432 7
  rwalk 4
  fws 2432 2432 2464 6
  rwalk 5
  fws 2464 2464 2496 6
  rwalk 5
  fby rx_jump rfl
  rwalk 2
  frs 64 2496 (Nat.toB256 2336) (by mvalh fp)
  rwalk 6
  fws 2336 2496 2496 3
  rwalk 2
  fws 64 2496 2496 3
  rwalk 1
  frs 2336 2496 (Nat.toB256 128) (by mval)
  rwalk 3
  fkr 2368 128 2496 54
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

/-- `Registration.bind(0, link)` with the link at 0xa80: free pointer 2912,
memory 2912 → 3104 bytes; 322 gas. The stamp is nonzero by `nz`. -/
theorem build_register_link (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (sz : M.size = 2912)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2912) {context authority : Nat}
    (ctx : mword M 2688 = Nat.toB256 context) (auth : mword M 2720 = Nat.toB256 authority)
    (acc : mword M 2752 = Nat.toB256 0) (nz : Nat.toB256 (bindHash 0 context authority 0) ≠ 0) :
    Reaches prog s (St b (Nat.toB256 2688 :: Nat.toB256 0 :: d :: S) M (G + 322)) t_094c_c29
      (Back G 3104) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  rwalk 3
  frs 64 2912 (Nat.toB256 2912) (by mvalh fp)
  rwalk 8
  fws 2944 2912 2976 9
  rwalk 5
  fws 2976 2976 3008 7
  rwalk 1
  frs 2688 3008 (Nat.toB256 context) (by mvalh ctx)
  rwalk 3
  fws 3008 3008 3040 6
  rwalk 2
  frs 2720 3040 (Nat.toB256 authority) (by mvalh auth)
  rwalk 3
  fws 3040 3040 3072 7
  rwalk 3
  frs 2752 3072 (Nat.toB256 0) (by mvalh acc)
  rwalk 3
  fws 3072 3072 3104 6
  rwalk 5
  fby rx_jump rfl
  rwalk 2
  frs 64 3104 (Nat.toB256 2912) (by mvalh fp)
  rwalk 6
  fws 2912 3104 3104 3
  rwalk 2
  fws 64 3104 3104 3
  rwalk 1
  frs 2912 3104 (Nat.toB256 160) (by mval)
  rwalk 3
  fks 2944 160 3104 60 (Nat.toB256 (bindHash 0 context authority 0)) (by
    simp (disch := mem_disch) only [FlatSafeOwner.read160, read_write_word, read_write_disj, Nat.reduceAdd]
    rw [read_write_self (by mem_disch) (B256.length_toBytes _).symm, lit_eq _ (by decide), toBytes_toB256,
      keccak_eq]
    simp only [← toU8_append, kec_toU8, Bytes.toNat, Bytes.toNat.aux, UInt8.reduceToNat, Nat.reduceMul,
      Nat.reduceAdd]
    rfl)
  rwalk 8
  fby rx_branchTo_succ (j := 6) (neg_ne nz) rfl
  rwalk 5
  exact ⟨_,back_ret sz,rx_ret⟩

end Blanc.Lift.Init.Member
