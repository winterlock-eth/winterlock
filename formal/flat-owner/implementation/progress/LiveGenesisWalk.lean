import FlatV.LiveGenesis

/-! Forward walk of `_genesis(material)` (entry 143): era 1's plan hash,
group 0's genesis head, its registration context and row 0's stamp. The
two `require(result != 0)` checks in `Registration.fact` and
`Registration.bind` pass by the premises `nzf` and `nzs`. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A word equation after normalisation. Unlike `wv` it never tries `rfl` or
`congr` on the numbers: both unfold large offsets such as `f + 1536`. -/
macro "wnorm" : tactic => `(tactic| first
  | (onorm <;> first | omega | (refine congrArg Nat.toB256 ?_; omega) |
      (apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega))
  | omega | (refine congrArg Nat.toB256 ?_; omega))

set_option hygiene false in
/-- `wrfp` whose new pointer is checked without unfolding large offsets. -/
macro "wrfpn " v:term:max : tactic => `(tactic| (
  refine Reaches.mstoreP (i' := 64) (L := L) (by onorm) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp : FlatSafeOwner.mword Mw 64 = Nat.toB256 $v := (vk wf).trans (by wnorm)
  replace kk := kk wf
  have wf := wfk wf
  clear wfk vk top))

/-- `_genesis(material)` (entry 143): era 1's plan hash, group 0's head,
its context and row 0's stamp. The two `require(result != 0)` checks pass
by `nzf` and `nzs`. -/
theorem genesisAny_fwd {pk f L : Nat} (fork : CoveredFork s.benvStat.fork) (hpk : pk < 2^256)
    (nzf : Edit.factHash 0 Flat.Storage.lsfId ≠ 0) (nzs : genesisStampOf s pk ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 2144 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 900)
    (gas : 8000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 pk :: tag :: S) M G) t_1fe5_c143 (Ret4 L 8000 M S G (f + 2144)) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_1fe5_c143
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 96)
  fpay 18
  fwalk 3
  wr (f)
  fpay 25
  fwalk 5
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 31
  fwalk 2
  rdfp
  fwalk 4
  wrfp (f + 224)
  fpay 16
  fwalk 2
  wr (f + 96)
  fpay 27
  fwalk 6
  wr (f + 128)
  fpay 37
  fwalk 9
  wr (f + 160)
  have v160 : mword Mw (f + 160) = Nat.toB256 Flat.Storage.lsfId := vk.trans (by unfold Flat.Storage.lsfId; wv)
  fpay 22
  fwalk 4
  wr (f + 192)
  have v192 : mword Mw (f + 192) = Nat.toB256 pk := vk
  carry v160 (f + 160)
  fpay 32
  fwalk 5
  -- `_genesisPlan(material)`
  refine Reaches.callRet (j := 185) (g := t_1400_c185) rfl
    (genesisPlan_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega))
    Ret1.ret fun D q run => ?_
  obtain ⟨_, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨m1', g1', r1, k1, eq1⟩ := FlatSafeOwner.genesisPlanRun (f := f + 224) (n := 0) ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  subst hx1 hm1
  clear eq1
  rw [Nat.mod_eq_of_lt hpk]
  have fp : mword m1 64 = Nat.toB256 (f + 512) := r1.free.trans (congrArg Nat.toB256 (by omega))
  replace v160 := (k1 (f + 160) (by omega) (by omega)).trans v160
  replace v192 := (k1 (f + 192) (by omega) (by omega)).trans v192
  have wf := af1.wf
  have al := af1.al
  have hM := af1.cap
  have grow1 := af1.grow
  have hcm := calc_mono hM
  have fin1 : f + 512 ≤ m1.size := by
    have := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  try unfold t_2051_c143
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 800)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 30
  fwalk 7
  wr (f + 608)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 28
  fwalk 6
  wr (f + 640)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 28
  fwalk 6
  wr (f + 672)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 28
  fwalk 6
  wr (f + 704)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 25
  fwalk 5
  wr (f + 736)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 25
  fwalk 5
  wr (f + 768)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 28
  fwalk 1
  rdfp
  fwalk 4
  wrfp (f + 992)
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 25
  fwalk 3
  rd (f + 160)
  rw [v160]
  fwalk 1
  wr (f + 800)
  have R : WordsAt Mw (f + 800) [Flat.Storage.lsfId] := ⟨vk, trivial⟩
  carry v160 (f + 160)
  carry v192 (f + 192)
  fpay 43
  fwalk 3
  rd (f + 192)
  rw [v192]
  fwalk 7
  wr (f + 832)
  wsnoc R pk
  carry v160 (f + 160)
  fpay 25
  fwalk 5
  wr (f + 864)
  wsnoc R 0
  carry v160 (f + 160)
  fpay 25
  fwalk 5
  wr (f + 896)
  wsnoc R 0
  carry v160 (f + 160)
  fpay 25
  fwalk 5
  wr (f + 928)
  wsnoc R 0
  carry v160 (f + 160)
  fpay 22
  fwalk 4
  wr (f + 960)
  wsnoc R 3
  carry v160 (f + 160)
  fpay 83
  fwalk 1
  rdfp
  fwalk 20
  -- the head encoder
  refine Reaches.callRet (j := 195) (g := t_4945_c195) rfl
    (headEnc_fwd (p := f + 1024) (r := f + 800)
      (T := 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff) fork
      (by wnorm) (by wnorm) (by wnorm) (by wnorm) (by wnorm) (by wnorm) (by wnorm) R (by omega) (by omega) hLb wf fp al hL hM
      (by omega) (by omega) (by omega) (by slen) (by omega)) RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx2, top2, af2, kp2, W, hg2⟩ := q
  cases e2
  subst hx2
  have fp := (kp2 64 (by omega)).trans fp
  replace v160 := (kp2 (f + 160) (by omega)).trans v160
  have wf := af2.wf
  have al := af2.al
  have hM := af2.cap
  have grow2 := af2.grow
  have hcm := calc_mono hM
  try unfold t_20fa_c143
  fpay 38
  fwalk 3
  rdfp
  fwalk 6
  wr (f + 992)
  have v992 : mword Mw (f + 992) = Nat.toB256 352 := vk.trans (by wnorm)
  wkeep W
  carry v160 (f + 160)
  fpay 16
  fwalk 2
  wrfp (f + 1376)
  carry v992 (f + 992)
  wkeep W
  carry v160 (f + 160)
  fpay 127
  fwalk 1
  rd (f + 992)
  rw [v992]
  fwalk 4
  kc (f + 1024) 352 96
  have hk := kec_wordsAt _ W
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk
  have eh : Hk ([0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff, 0, 0, 0, 0,
      Flat.Storage.lsfId, pk, 0, 0, 0, 3].flatMap (be 32)) = genesisHeadOf pk := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, genesisHeadOf, List.append_assoc]
  rw [hk, eh]
  fwalk 1
  wr (f + 512)
  have H : WordsAt Mw (f + 512) [genesisHeadOf pk] := ⟨vk, trivial⟩
  carry v160 (f + 160)
  fpay 30
  fwalk 7
  wr (f + 544)
  wsnoc H 0
  carry v160 (f + 160)
  fpay 19
  fwalk 3
  wr (f + 576)
  wsnoc H 1
  carry v160 (f + 160)
  fpay 32
  fwalk 5
  -- `_domainOf(plan)`
  refine Reaches.callRet (j := 203) (g := t_3880_c203) rfl
    (domainOf_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega))
    Ret1.ret fun D q run => ?_
  obtain ⟨_, _, m3, g3, e3, af3, hg3⟩ := q
  cases e3
  obtain ⟨m3', g3', r3, k3, eq3⟩ := domainOfRun (f := f + 1376) (n := 0) ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have hm3 := St.memory_inj eq3
  subst hx3 hm3
  clear eq3
  have fp : mword m3 64 = Nat.toB256 (f + 1536) := r3.free.trans (congrArg Nat.toB256 (by omega))
  replace v160 := (k3 (f + 160) (by omega) (by omega)).trans v160
  replace H := H.keep fun j h1 h2 => k3 j (by omega) (by first | omega | (simp at h2; omega))
  have wf := af3.wf
  have al := af3.al
  have hM := af3.cap
  have grow3 := af3.grow
  have hcm := calc_mono hM
  have fin3 : f + 1536 ≤ m3.size := by
    have := af3.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  try unfold t_214a_c143
  fpay 54
  fwalk 4
  rdfp
  fwalk 8
  -- the context encoder
  refine Reaches.callRet (j := 200) (g := t_49ec_c200) rfl
    (ctxEnc_fwd (p := f + 1568) (h := f + 512) fork (by wnorm) (by wnorm) (by wnorm) rfl H (by omega) (by omega)
      hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m4, g4, e4, hx4, top4, af4, kp4, W2, hg4⟩ := q
  cases e4
  subst hx4
  have fp := (kp4 64 (by omega)).trans fp
  replace v160 := (kp4 (f + 160) (by omega)).trans v160
  have wf := af4.wf
  have al := af4.al
  have hM := af4.cap
  have grow4 := af4.grow
  have hcm := calc_mono hM
  try unfold t_215e_c143
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f + 1536)
  have v1536 : mword Mw (f + 1536) = Nat.toB256 160 := vk.trans (by wnorm)
  wkeep W2
  carry v160 (f + 160)
  fpay 16
  fwalk 2
  wrfp (f + 1728)
  carry v1536 (f + 1536)
  wkeep W2
  carry v160 (f + 160)
  fpay 118
  fwalk 1
  rd (f + 1536)
  rw [v1536]
  fwalk 3
  kc (f + 1568) 160 60
  have hk2 := kec_wordsAt _ W2
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul] at hk2
  have pm : genesisPlanOf pk % 2^256 = genesisPlanOf pk := genesisPlanOf_mod pk
  have ec : Hk (List.flatMap (be 32) [domainWord s (genesisPlanOf pk % 2 ^ 256), 0, genesisHeadOf pk, 0, 1]) =
      genesisContextOf s pk := by
    rw [pm]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, genesisContextOf, contextWord, List.append_assoc]
  rw [hk2, ec]
  fwalk 7
  rdfp
  fwalk 4
  wrfpn (f + 1824)
  carry v160 (f + 160)
  fpay 19
  fwalk 3
  wr (f + 1728)
  have Lk : WordsAt Mw (f + 1728) [genesisContextOf s pk] := ⟨vk, trivial⟩
  carry v160 (f + 160)
  fpay 44
  fwalk 7
  rd (f + 160)
  rw [v160]
  fwalk 1
  -- `Registration.fact(role 0, LSF)`
  refine Reaches.callRet (j := 135) (g := t_1a62_c135) rfl
    (fact_fwd fork (by decide)
      (by simp only [zero_b256, toNat_toB256', Nat.zero_mod, Nat.mod_eq_of_lt lsfId_lt]; exact nzf)
      hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret fun D q _ => ?_
  obtain ⟨_, _, m5, g5, e5, hx5, fp, af5, k5, hg5⟩ := q
  cases e5
  subst hx5
  simp only [zero_b256, toNat_toB256', Nat.zero_mod, Nat.mod_eq_of_lt lsfId_lt]
  replace Lk := Lk.keep fun j h1 h2 => k5 j (by omega) (by first | omega | (simp at h2; omega))
  have wf := af5.wf
  have al := af5.al
  have hM := af5.cap
  have grow5 := af5.grow
  have hcm := calc_mono hM
  have fin5 : f + 1824 + 128 ≤ m5.size := by
    have := af5.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  try unfold t_219b_c143
  fpay 14
  fwalk 2
  wr (f + 1760)
  wsnoc Lk (Edit.factHash 0 Flat.Storage.lsfId)
  fpay 24
  fwalk 5
  wr (f + 1792)
  wsnoc Lk 0
  fpay 21
  fwalk 1
  -- `Registration.bind(0, link)`
  refine Reaches.callRet (j := 201) (g := t_38c9_c201) rfl
    (bind_fwd (lp := f + 1728) fork (by wnorm) (by omega) (by omega) Lk
      (by onorm; exact nzs)
      hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret fun D q _ => ?_
  obtain ⟨_, _, m6, g6, e6, hx6, fp, af6, k6, hg6⟩ := q
  cases e6
  have wf := af6.wf
  have al := af6.al
  have hM := af6.cap
  have grow6 := af6.grow
  have hcm := calc_mono hM
  have fin6 : f + 2144 ≤ m6.size := by
    have := af6.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    omega
  try unfold t_21a9_c143
  fpay 40
  fwalk 9
  exact Reaches.ret ⟨_, _, _, _, _, _, _, rfl, fp.trans (congrArg Nat.toB256 (by omega)),
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- `genesisAny_fwd` for memory already holding the free pointer's word. -/
theorem genesis_fwd {pk f L : Nat} (fork : CoveredFork s.benvStat.fork) (hpk : pk < 2^256)
    (nzf : Edit.factHash 0 Flat.Storage.lsfId ≠ 0) (nzs : genesisStampOf s pk ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 2144 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 900)
    (gas : 8000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 pk :: tag :: S) M G) t_1fe5_c143 (Ret4 L 8000 M S G (f + 2144)) :=
  genesisAny_fwd (big := by omega) fork hpk nzf nzs hLb wf fp al hL hM hf lo room gas

end Blanc.Lift.FlatSafeOwner.Live
