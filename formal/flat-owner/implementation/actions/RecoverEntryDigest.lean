import FlatV.RecoverCopy
import FlatV.LiveDigest

/-! Forward walk of `resetDigest(signer, next, accepting, deadline)` (entry 97, join 16):
`head(uint64(signer >> 64))` (entry 89), the encoder of `abi.encode(head, next, deadline)`
(entry 127 with its join 191 and the argument checks 163 and 160), the body hash and
`_statement` (entry 128). The returned word is `Reset.resetHash` (`Reset.digest` on the run). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with one known word `v`, the free pointer `q`, memory at most `T` bytes and the
state's accounts unchanged. -/
abbrev EncRet (L c : Nat) (B : Devm) (M : Mem) (S : List B256) (G v q T : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ b'.state = B.state ∧ x = Nat.toB256 v ∧ v ≤ m.size ∧
    m.size ≤ T ∧ mword m 64 = Nat.toB256 q ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem EncRet.ret {L c v q T : Nat} {B : Devm} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : EncRet L c B M S G v q T o) : ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The encoder of `abi.encode(head, next, deadline)` (entry 127, join 191) at `p`: the three
head words read at `j`, the plan's era and row (checked as `uint64` and `uint128`), profile and
material, and the deadline; returns `p + 256`, the free pointer `q` unchanged. -/
theorem encode {pv : B256} {p q j dl v T L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpv : pv = Nat.toB256 p) (hv : v = p + 256) (he : cdw s 36 < 2^64) (hr : cdw s 68 < 2^128) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 q) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hj : j + 96 ≤ M.size) (hpL : p + 256 ≤ L) (hp : 96 ≤ p) (lo : 128 ≤ q)
    (fin : q ≤ M.size) (hT : M.size ≤ T) (hpT : p + 287 ≤ T) (room : S.length ≤ 900)
    (gas : 1500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pv :: Nat.toB256 dl :: Nat.toB256 36 :: Nat.toB256 j :: tag :: S) M G)
      t_4510_c127 (EncRet L 1500 b M S G v q T) := by
  subst hpv hv
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4510_c127
  fpay 38
  fwalk 8
  rd (j)
  fwalk 1
  wrt (p)
  have t1 : Mw.size ≤ T := by omega
  clear top
  fpay 37
  fwalk 4
  rd (j + 32)
  fwalk 4
  wrt (p + 32)
  have t2 : Mw.size ≤ T := by omega
  clear top
  fpay 37
  fwalk 4
  rd (j + 64)
  fwalk 4
  wrt (p + 64)
  have t3 : Mw.size ≤ T := by omega
  clear top
  fpay 43
  fwalk 2
  refine Reaches.jump (g := t_454a_c191) rfl ?_
  try unfold t_454a_c191
  fwalk 5
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 36) (by decide) he (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b1, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, eq1, _⟩ := arg64 run
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear run eq1
  try unfold t_455c_c191
  fpay 23
  fwalk 5
  wrt (p + 96)
  have t4 : Mw.size ≤ T := by omega
  clear top
  fpay 36
  fwalk 6
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 68) (by decide) hr (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, _, _, e2, _⟩ := r
  cases e2
  obtain ⟨_, eq2, _⟩ := arg128 run
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sb1
  clear run eq2
  try unfold t_457f_c191
  fpay 23
  fwalk 5
  wrt (p + 128)
  have t5 : Mw.size ≤ T := by omega
  clear top
  fpay 31
  fwalk 7
  wrt (p + 160)
  have t6 : Mw.size ≤ T := by omega
  clear top
  fpay 34
  fwalk 8
  wrt (p + 192)
  have t7 : Mw.size ≤ T := by omega
  clear top
  fpay 37
  fwalk 9
  wrt (p + 224)
  have t8 : Mw.size ≤ T := by omega
  clear top
  fpay 26
  fwalk 3
  exact Reaches.ret ⟨_, _, _, _, rfl, sb2, by wv, by omega, t8, fp,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- Join 16 of `resetDigest`: `head(uint64(signer >> 64))`, the encoder, the body hash and
`_statement(op, signer, body)`. The head call is budgeted for `headPubAll_fwd` (23,000 gas,
`f + 2432` bytes). -/
private theorem path {op a z : B256} {dl role f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op.toNat < 7) (shape : ResetShape s) (gh : GenesisHashes s b)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ cdw s 4 / 2^64 = 0))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM0 : M.size + 4800 ≤ L) (hf : f + 7200 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 12)
    (gas : 69000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (op :: a :: z :: Nat.toB256 dl :: Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0d0a_c16 (Ret1 L 69000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hs := shape.signer
  have hcm0 := calc_mono (show M.size ≤ L by omega)
  obtain ⟨K, hK⟩ : ∃ K, L = K + 4736 := ⟨L - 4736, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold t_0d0a_c16
  fpay 46
  fwalk 10
  refine Reaches.secondR (y := Nat.toB256 (cdw s 4 / 2^64))
    (by onorm; congr 1; simp only [and128l, Nat.reducePow]; omega) ?_
  -- `head(uint64(signer >> 64))`
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPub_fwd (L := K) fork (by omega) ngh (by omega) wf fp al (by omega) (by omega) (by omega) lo fin
      (by slen) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  have hg1' : G + calculateMemoryGasCost M.size ≤ g1 + calculateMemoryGasCost m1.size + 23046 := by omega
  clear hg1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, _, _, _⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ (by omega) run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run
  have fp1 : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have fp := fp1
  have wf := room1.wf
  have al := af1.al
  have cap1 := af1.cap
  have grow1 := af1.grow
  have flo := room1.low
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have hl := hin.lo
  have hh := hin.hi
  try unfold t_0d2a_c16
  fpay 55
  fwalk 4
  rdfp
  fwalk 8
  -- the encoder at `fe + 32`
  refine Reaches.callRet (j := 127) (g := t_4510_c127) rfl
    (encode (p := fe + 32) (v := fe + 288) (T := K + 320) fork (by onorm; congr 1; omega) (by omega) shape.era shape.row hLb wf fp al
      hL hM (by omega) (by omega) (by omega) flo fin1 (by omega) (by omega) (by slen) (by omega))
    EncRet.ret fun D q _ => ?_
  obtain ⟨b2, _, m2, g2, e2, sb2, hx, top2, cap2, fp2, af2, hg2⟩ := q
  cases e2
  subst hx
  have fp := fp2
  have wf := af2.wf
  have al := af2.al
  have grow2 := af2.grow
  have hM : m2.size ≤ L := af2.cap
  have hcm := calc_mono hM
  try unfold t_0a07_c16
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (fe)
  have s1 : Mw.size ≤ K + 320 := by omega
  clear top
  have v0 : mword Mw fe = Nat.toB256 256 := vk.trans (by wv)
  fpay 16
  fwalk 2
  refine Reaches.mstoreP (i' := 64) (L := L) (by onorm) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp : mword Mw 64 = Nat.toB256 (fe + 288) := vk wf
  replace kk := kk wf
  have wf := wfk wf
  clear wfk vk
  have s2 : Mw.size ≤ K + 320 := by omega
  clear top
  carry v0 fe
  fpay 120
  fwalk 1
  rd (fe)
  rw [v0]
  fwalk 3
  kc (fe + 32) 256 78
  fwalk 1
  refine Reaches.callRet (j := 128) (g := t_1d05_c128) rfl
    (statement_fwd fork hop shape.signer (gh.state (sb2.trans sb1)) hLb wf fp al hL (by omega) (by omega)
      (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m3, g3, e3, af3, hg3⟩ := q
  cases e3
  have cm3 := calc_mono af3.cap
  try unfold t_0d3e_c16
  fpay 35
  fwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, af3.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `resetDigest(signer, next, accepting, deadline)` (entry 97) returns: role 0 is the release
(`Op.Release`, 4), any other role the acceptance (`Op.Accept`, 5). -/
theorem digest {role dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (shape : ResetShape s)
    (gh : GenesisHashes s b) (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ cdw s 4 / 2^64 = 0))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 4800 ≤ L) (hf : f + 7200 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 12)
    (gas : 70000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
      tag :: S) M G) t_0cf7_c97 (Ret1 L 70000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_0cf7_c97
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_0d01_c97
    fpay 20
    fwalk 2
    refine Reaches.jump (g := t_0d0a_c16) rfl ?_
    exact Reaches.mono (path fork (by decide) shape gh ngh hLb wf fp al hL hM hf lo fin room (by omega))
      fun o h => Ret1.from h (Nat.le_refl _) (by omega) (by decide) (Nat.le_refl _)
  · try unfold t_0d07_c97
    fpay 20
    fwalk 2
    exact Reaches.mono (path fork (by decide) shape gh ngh hLb wf fp al hL hM hf lo fin room (by omega))
      fun o h => Ret1.from h (Nat.le_refl _) (by omega) (by decide) (Nat.le_refl _)

end Blanc.Lift.FlatSafeOwner.Live.Recover
