import FlatV.ViewDigestArgs
import FlatV.LiveDigest
import FlatV.LiveGenesis
import FlatV.LiveBuiltin
import FlatV.EditDigest
import FlatV.EditDigestEncoding
import FlatV.EditDigestHead
import FlatV.LiveHeadAll

/-! `editDigest(signer, target, next, possession, deadline)` (route 213): the
decoder (entry 79), entry 80 and its join 17: the head of the target's group
(89), the body encoder (129) with the calldata key encoder (197) and its field
checks (181, 163, 182), the body hash and `_statement` (128). The walks of the
encoders and of join 17 follow the update helper's (proof/update,
UpdateEncoding and UpdateEntryDigest), with the views head walk
`headPubEvery_fwd` (every group, era 1's group 0 included). The value comes from
`Edit.edit_digest_bytes` on the constructed run. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def editDigestSelector : Nat := 0xe0651b00

/-- The head check of the six-word calldata struct `Key` (entry 161). -/
theorem struct6_fwd {a n : Nat} (hn : n < 2^255) (fit : a + 192 ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3d1b_c161 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_3d1b_c161
  fpay 44
  cwalk 9
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_0cf1_c15
    fpay 29
    cwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `editDigest(uint128,uint128,Key,bool,uint64)` (entry 79): the signer, the
target, the key's start 68, the flag and the deadline. -/
theorem editArgs (fork : CoveredFork s.benvStat.fork)
    (lo : 324 ≤ s.data.length) (hi : s.data.length < 2^255) (w4 : cdw s 4 < 2^128)
    (w36 : cdw s 36 < 2^128) (w260 : cdw s 260 < 2) (w292 : cdw s 292 < 2^64)
    (room : S.length ≤ 990) (gas : 1500 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_4262_c79
      (Args5 b M S G 1500 (cdw s 4) (cdw s 36) 68 (cdw s 260) (cdw s 292)) := by
  have push := fork.rules_push0
  unfold t_4262_c79
  fpay 60
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4277_c79
  fpay 30
  cwalk 4
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) w4 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg128 (off := 4) run
  have hx1 := (List.cons.inj (St.stack_inj e2)).1
  have hs1 := St.state_inj e2
  rw [show (4:Nat) % 2^256 = 4 by norm_num] at hx1
  subst hx1
  clear e2 run
  try unfold t_4280_c79
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 36) (by decide) w36 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg128 (off := 36) run
  have hx2 := (List.cons.inj (St.stack_inj e2)).1
  have hs2 := St.state_inj e2
  rw [show (36:Nat) % 2^256 = 36 by norm_num] at hx2
  subst hx2
  clear e2 run
  try unfold t_428e_c79
  fpay 45
  cwalk 9
  try onorm
  refine Reaches.callRet (j := 161) (g := t_3d1b_c161) rfl
    (struct6_fwd (a := 68) hi (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2⟩ := structSix run
  have hx3 := (List.cons.inj (St.stack_inj e2)).1
  have hs3 := St.state_inj e2
  subst hx3
  clear e2 run
  try unfold t_429d_c79
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 162) (g := t_3d2b_c162) rfl
    (boolArg_fwd (a := 260) (by decide) w260 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := argBool (off := 260) run
  have hx4 := (List.cons.inj (St.stack_inj e2)).1
  have hs4 := St.state_inj e2
  rw [show (260:Nat) % 2^256 = 260 by norm_num] at hx4
  subst hx4
  clear e2 run
  try unfold t_42ac_c79
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 292) (by decide) w292 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg64 (off := 292) run
  have hx5 := (List.cons.inj (St.stack_inj e2)).1
  have hs5 := St.state_inj e2
  rw [show (292:Nat) % 2^256 = 292 by norm_num] at hx5
  subst hx5
  clear e2 run
  try unfold t_3dbd_c79
  fpay 50
  cwalk 11
  try onorm
  exact Reaches.ret ⟨_, _, rfl, hs5.trans (hs4.trans (hs3.trans (hs2.trans hs1))), by omega⟩

theorem and160r (n : Nat) : n &&& 1461501637330902918203684832716283019655932542975 = n % 2^160 := by
  rw [Nat.and_comm]
  exact mask160 n

theorem and8r (n : Nat) : n &&& 255 = n % 256 := by
  rw [Nat.and_comm]
  exact mask8 n

set_option hygiene false in
/-- Close an arm whose mask check contradicts the calldata width. -/
macro "vbadw" : tactic => `(tactic| (
  (try onorm at h) <;>
  (try simp only [mask160, mask8, and160r, and8r, Nat.reducePow] at h) <;>
  (try bad)))

/-- The `address` check of a calldata word (entry 181). -/
theorem arg160_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^160) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f19_c181 (Leaf1 M S G 200) := by
  unfold t_3f19_c181
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · vbadw
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The `uint8` check of a calldata word (entry 182). -/
theorem arg8_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2^8) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f3c_c182 (Leaf1 M S G 200) := by
  unfold t_3f3c_c182
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · vbadw
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- A return with the arguments popped, memory grown below `L`, the words
below `a` kept, at most `c` spent out of the potential. -/
abbrev Ret0K (L c : Nat) (M : Mem) (S : List B256) (G a : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ After L M m ∧ a + 192 ≤ m.size ∧
    (∀ j, j + 32 ≤ a → mword m j = mword M j) ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem Ret0K.ret {L c a : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret0K L c M S G a o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The calldata key encoder (entry 197): the six words of `next` at `pos`. -/
theorem encodeKey_fwd {pos f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hp : pos + 192 ≤ L) (hpf : f ≤ pos) (lo : 128 ≤ f)
    (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 1500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 68 :: Nat.toB256 pos :: tag :: S) M G) t_45ff_c197
      (Ret0K L 1500 M S G pos) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have f1 := fits.account
  have f2 := fits.first
  have f3 := fits.depth
  have f4 := fits.mask
  simp only [keyWord, Nat.reducePow, Nat.reduceAdd, Nat.reduceMod] at f1 f2 f3 f4
  have kp : ∀ j, j + 32 ≤ pos → mword M j = mword M j := fun _ _ => rfl
  unfold t_45ff_c197
  fpay 20
  cwalk 4
  wr (pos)
  pkeep kp pos
  fpay 34
  cwalk 8
  wr (pos + 32)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160_fwd (a := 132) (by decide) f1 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_462e_c197
  fpay 23
  cwalk 5
  wr (pos + 64)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 164) (by decide) f2 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_4649_c197
  fpay 23
  cwalk 5
  wr (pos + 96)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 196) (by decide) f3 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_465d_c197
  fpay 23
  cwalk 5
  wr (pos + 128)
  pkeep kp pos
  fpay 36
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 228) (by decide) f4 (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_4671_c197
  fpay 23
  cwalk 5
  wr (pos + 160)
  pkeep kp pos
  fpay 22
  cwalk 2
  exact Reaches.ret ⟨_, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega, kp, by omega⟩

/-- The body encoder of `editDigest` (entry 129): target, the head's three
words at `j`, the key and the deadline at `p`; returns `p + 352`. -/
theorem encodeBody_fwd {p j dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (hj : j + 96 ≤ f) (hj128 : 128 ≤ j) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 352 ≤ L) (hpf : f + 32 ≤ p) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 2500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 dl :: Nat.toB256 68 :: Nat.toB256 j ::
      Nat.toB256 (cdw s 36) :: tag :: S) M G) t_467b_c129
      (RetQ L 2500 M S G (p + 352) p (fun _ => True)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_467b_c129
  fpay 23
  fwalk 5
  wr (p)
  pkeep kp p
  fpay 43
  fwalk 9
  rd (j)
  fwalk 1
  wr (p + 32)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (j + 32)
  fwalk 4
  wr (p + 64)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (j + 64)
  fwalk 4
  wr (p + 96)
  pkeep kp p
  fpay 49
  fwalk 2
  refine Reaches.jump (g := t_46cd_c193) rfl ?_
  try unfold t_46cd_c193
  fwalk 7
  try onorm
  refine Reaches.callRet (j := 197) (g := t_45ff_c197) rfl
    (encodeKey_fwd (pos := p + 128) fork fits hLb wf fp al hL hM (by omega) (by omega) lo (by omega) (by slen)
      (by omega)) Ret0K.ret fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, af1, -, kp1, hg1⟩ := r
  cases e1
  have fp : mword m1 64 = Nat.toB256 f := (kp1 64 (by omega)).trans fp
  have wf := af1.wf
  have al := af1.al
  have hM : m1.size ≤ L := af1.cap
  have hcm := calc_mono hM
  have gr1 := af1.grow
  try unfold t_46da_c193
  fpay 29
  fwalk 7
  wr (p + 320)
  fpay 34
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    fun j hj => (kk j (Or.inl (by omega))).trans ((kp1 j (by omega)).trans (kp j hj)), trivial, by omega⟩

set_option maxRecDepth 8192 in
/-- Join 17 of `editDigest`: the head of the target's group (89), the body
encoding (129), its hash and `_statement(op, signer, body)` (128). -/
theorem editJoin {op role dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (hop : op < 7)
    (fits : Edit.Fits s 68) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 12000 ≤ L) (hf : f + 12000 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 10)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 op :: Nat.toB256 4102 :: Nat.toB256 0 :: Nat.toB256 dl ::
      Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0fd0_c17 (Ret1 L 72000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  have cK := calc_mono (show L - 6016 ≤ L by omega)
  have cJ := calc_mono (show L - 2048 ≤ L by omega)
  have m36 : (340282366920938463463374607431768211455 &&& cdw s 36) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 / 18446744073709551616 =
      cdw s 36 / 2^64 % 2^64 := by
    rw [mask128]
    omega
  have hg : cdw s 36 / 2^64 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  unfold t_0fd0_c17
  fpay 49
  fwalk 11
  try onorm
  try rw [m36]
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPubEvery_fwd (L := L - 6016) fork gh (by omega) wf fp al (by omega) (by omega) (by omega) lo big
      (by slen) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, flo, fhi, keep1⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run m36 hg
  have fp : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have wf := room1.wf
  have al := af1.al
  have grow1 := af1.grow
  have cap1 := af1.cap
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have hl := hin.lo
  have hh := hin.hi
  have gh := gh.state sb1
  try unfold t_0ff1_c17
  fpay 58
  fwalk 4
  rdfp
  fwalk 9
  try onorm
  refine Reaches.second_eq' (y := Nat.toB256 (fe + 32)) (by congr 1; omega) ?_
  refine Reaches.callRet (j := 129) (g := t_467b_c129) rfl
    (encodeBody_fwd (p := fe + 32) (j := hp) (L := L - 2048) fork fits (by omega) (by omega) (by omega) wf fp al
      (by omega) (Nat.le_trans cap1 (Nat.sub_le_sub_left (by decide) L)) (by omega) (by omega) (by omega) fin1
      (by slen) (by omega)) RetQ.ret
    fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, hsz2, af2, kp2, -, hg2⟩ := q
  cases e2
  subst hx2
  have hb := Edit.headWords_bounds (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
    (cdw s 36 / 2^64 % 2^64) (sto_lt _ _ _)
  rw [show fe + 32 = 32 + fe by omega] at run
  obtain ⟨m2', g2', eq2, -, -, -⟩ := Edit.digestEncoding (n := 0) ht hin.digest hin.epoch hin.writes hb.2.1 hb.2.2
    hh ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have sb2 : b2.state = b1.state := St.state_inj eq2
  clear eq2
  have gh := gh.state sb2
  have fp : mword m2 64 = Nat.toB256 fe := (kp2 64 (by omega)).trans fp
  have wf := af2.wf
  have al := af2.al
  have cap2 := af2.cap
  have grow2 := af2.grow
  have hM : m2.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_0a07_c17
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (fe)
  have v0 : mword Mw fe = Nat.toB256 352 := vk.trans (by wv)
  have s1 : Mw.size ≤ L - 2048 := by omega
  clear top
  fpay 16
  fwalk 2
  wrfpt (fe + 384)
  have s2 : Mw.size ≤ L - 2048 := by omega
  clear top
  carry v0 fe
  fpay 336
  fwalk 1
  rd (fe)
  rw [v0]
  fwalk 3
  kc (fe + 32) 352 96
  fwalk 1
  refine Reaches.callRet (j := 128) (g := t_1d05_c128) rfl
    (statement_fwd fork (by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]; omega) hs gh hLb wf fp al hL
      (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m3, g3, e3, af3, hg3⟩ := q
  cases e3
  have cm3 := calc_mono af3.cap
  try unfold t_1006_c17
  fpay 37
  fwalk 9
  exact Reaches.ret ⟨_, _, _, _, rfl, af3.trans (by omega) (Nat.le_refl _), by omega⟩

/-- Entry 80: operation 1 (edit) for role 0, operation 2 (possession) for role 1. -/
theorem editBody {role dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (hrole : role ≤ 1)
    (fits : Edit.Fits s 68) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 12000 ≤ L) (hf : f + 12000 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 10)
    (gas : 73000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fbd_c80 (Ret1 L 73000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_0fbd_c80
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun hz => ?_) (fun hn => ?_)
  · have r0 : role = 0 := by
      have e := congrArg B256.toNat hz
      rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)] at e
      exact e
    subst r0
    try unfold t_0fc7_c80
    fpay 14
    fwalk 2
    refine Reaches.jump (g := t_0fd0_c17) rfl ?_
    try onorm
    exact Reaches.mono (editJoin (op := 1) fork (by decide) fits hs ht gh hLb wf fp al hL hM hf lo big
      (by slen) (by omega)) fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
  · have r1 : role = 1 := by
      have : role ≠ 0 := by
        rintro rfl
        exact hn rfl
      omega
    subst r1
    try unfold t_0fcd_c80
    fpay 4
    fwalk 2
    try onorm
    exact Reaches.mono (editJoin (op := 2) fork (by decide) fits hs ht gh hLb wf fp al hL hM hf lo big
      (by slen) (by omega)) fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

/-- `editDigest` returns `_statement(possession ? Possess : Edit, signer,
keccak(abi.encode(target, head(uint64(target >> 64)), next, deadline)))`. The
key encoder checks the widths of `next`'s account, first epoch, depth and mask
(`Edit.Fits`). Every target group is covered, era 1's group 0 included (its
head computed by `_genesis`); `GenesisHashes` covers the `require`s of the
genesis and row lookups. -/
theorem editDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 324 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = editDigestSelector)
    (signer : cdw s 4 < 2^128) (target : cdw s 36 < 2^128) (fits : Edit.Fits s 68)
    (possession : cdw s 260 < 2) (deadline : cdw s 292 < 2^64)
    (gh : GenesisHashes s b) (gas : 80000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Edit.editHash s b (cdw s 260) (cdw s 292))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 213) (cost := 88) (f := t_0398_c213) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_0398_c213
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 79) (g := t_4262_c79) rfl
    (editArgs fork lo hi signer target possession deadline (by simp) (by omega)) Args5.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL12288⟩ : ∃ L, L = 12288 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have k1 : calculateMemoryGasCost L = 1440 := by subst hL12288; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_03a6_c213
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 80) (g := t_0fbd_c80) rfl
    (editBody (L := L) fork (by omega) fits signer target (gh.state sb1) hLb
      wf fp al hL (by rw [startSize]; omega) (by omega) (by decide) (by rw [startSize]) (by simp) (by omega))
    Ret1.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, fe, sa2, eq2, room2, flo, fhi, _⟩ :=
    Edit.edit_digest_bytes (n := 0) fork signer target (by omega)
      ⟨wf, fp, by decide, by simp only [Edit.editDigestSpace]; norm_num⟩ run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have cm2 := calc_mono cap2
  simp only [Edit.editDigestSpace] at fhi
  have fpm : mword m2 64 = Nat.toB256 fe := room2.free
  have fin : fe ≤ m2.size := by
    have := af2.fin
    rw [fpm, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨K, hK⟩ : ∃ K, K = L + 32 := ⟨_, rfl⟩
  have kK : calculateMemoryGasCost K = 1444 := by subst hK hL12288; decide
  rw [Edit.editHash_state sb1, ← toBytes_toB256]
  exact returnWord (L := K) rfl fork (by omega) room2.wf room2.free af2.al (by omega) (by omega) (by omega)
    room2.low (by omega) (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
