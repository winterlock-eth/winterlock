import FlatV.LivePlanHash
import FlatV.LiveRowAt

/-! Forward walks of the statement digest: the operation range check
(entry 211), the statement encoder (210), `_statementOf` (192),
`_statement` (128, with the signer's row) and the body hash in front of it
(165). -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with one known word `v` (an end pointer inside memory) and the
free pointer `q`. -/
abbrev RetP (L c : Nat) (M : Mem) (S : List B256) (G v q : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ x = Nat.toB256 v ∧ v ≤ m.size ∧
    mword m 64 = Nat.toB256 q ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetP.ret {L c v q : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome)
    (h : RetP L c M S G v q o) : ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The free pointer after a callee, with its bounds. -/
theorem _root_.Blanc.Lift.Forward.After.free {L : Nat} {M m : Mem} (h : After L M m) :
    ∃ f', mword m 64 = Nat.toB256 f' ∧ 128 ≤ f' ∧ f' ≤ m.size ∧ m.size ≤ L ∧ M.size ≤ m.size ∧
      Mem.Wf m ∧ m.size % 32 = 0 :=
  ⟨_, h.fp, h.lo, h.fin, h.cap, h.grow, h.wf, h.al⟩

/-- The operation is one of the seven. -/
theorem op_fwd {op : B256} (fork : CoveredFork s.benvStat.fork) (hop : op.toNat < 7)
    (room : S.length ≤ 1000) (gas : 100 ≤ G) :
    Reaches prog s (St b (op :: tag :: S) M G) t_48ef_c211 (Leaf0 M S G 100) := by
  have push := fork.rules_push0
  unfold t_48ef_c211
  fpay 33
  fwalk 5
  refine Reaches.branchTo_cases (g := t_16f6_c29) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [← toB256_toNat op] at h
    first
      | (onorm at h; simp only [flag_eq_zero] at h; omega)
      | (onorm at h; omega)
  · try unfold t_16f6_c29
    fpay 21
    fwalk 2
    exact Reaches.ret ⟨_, _, rfl, by omega⟩

/-- The statement encoder: domain, operation, signer, stamp and body at `p`;
returns `p + 160`. -/
theorem encode_fwd {body st z op d pv : B256} {p f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpv : pv = Nat.toB256 p) (hop : op.toNat < 7) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 160 ≤ L) (hp96 : 96 ≤ p) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 990)
    (gas : 600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pv :: body :: st :: z :: op :: d :: tag :: S) M G) t_4c5c_c210
      (RetP L 600 M S G (p + 160) f) := by
  subst hpv
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4c5c_c210
  fpay 17
  fwalk 3
  wr (p)
  fpay 36
  fwalk 6
  refine Reaches.callRet (j := 211) (g := t_48ef_c211) rfl (op_fwd fork hop (by slen) (by omega))
    Leaf0.ret fun D q _ => ?_
  obtain ⟨_, _, e1, hg1⟩ := q
  cases e1
  try unfold t_4c6c_c210
  fpay 23
  fwalk 5
  wr (p + 32)
  fpay 28
  fwalk 6
  wr (p + 64)
  fpay 22
  fwalk 4
  wr (p + 96)
  fpay 22
  fwalk 4
  wr (p + 128)
  fpay 36
  fwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, by first | rfl | (onorm <;> first | rfl | (congr 1; omega)), by omega, fp,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- `_statementOf(op, signer, stamp, body)`: the domain, then the encoded
statement hashed. -/
theorem statementOf_fwd {body st z op : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op.toNat < 7) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 352 ≤ L) (hf : f + 640 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 24)
    (gas : 11500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (body :: st :: z :: op :: tag :: S) M G) t_37b5_c192 (Ret1 L 11500 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_37b5_c192
  fpay 27
  fwalk 4
  obtain ⟨K, hK⟩ : ∃ K, L = K + 192 := ⟨L - 192, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  refine Reaches.callRet (j := 199) (g := t_391f_c199) rfl
    (domain_fwd (L := K) fork (by omega) wf fp al (by omega) (by omega) (by omega) lo fin (by slen)
      (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨f1, fp, lo1, fin1, cap1, grow1, wf, al⟩ := af1.free
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_37be_c192
  fpay 67
  fwalk 6
  rdfp
  fwalk 10
  refine Reaches.callRet (j := 210) (g := t_4c5c_c210) rfl
    (encode_fwd (p := f1 + 32) fork (by first | rfl | (onorm <;> first | rfl | (congr 1; omega))) hop hLb wf fp al hL hM (by omega) (by omega) lo1 fin1 (by slen)
      (by omega)) RetP.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx, top2, fp, af2, hg2⟩ := q
  cases e2
  subst hx
  have wf := af2.wf
  have al := af2.al
  have grow2 := af2.grow
  have hM : m2.size ≤ L := af2.cap
  have hcm := calc_mono hM
  try unfold t_37d6_c192
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f1)
  have v0 : mword Mw f1 = Nat.toB256 160 := vk.trans (by wv)
  fpay 16
  fwalk 2
  wrfp (f1 + 192)
  carry v0 f1
  fpay 352
  fwalk 1
  rd (f1)
  rw [v0]
  fwalk 3
  kc (f1 + 32) 160 60
  fwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
