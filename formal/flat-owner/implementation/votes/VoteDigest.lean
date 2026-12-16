import FlatV.VoteSplit
import FlatV.SignDigest

/-! `SafeEnvelope.digest` (entry 189), forward: the EIP-712 domain of the
caller, the SafeMessage or SafeTx body (with the calldata copy of entry 209),
and the final `0x1901` hash (join 53). The word it returns is the backward
`Sign.digest`'s. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 16000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with a known word, memory grown below `L`, the free pointer word kept, no gas gained. -/
abbrev RetK (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (v : B256) (e : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (v :: S) m g) ∧ Mem.Wf m ∧ m.size % 32 = 0 ∧ M.size ≤ m.size ∧
    m.size ≤ L ∧ e ≤ m.size ∧ FlatSafeOwner.mword m 64 = FlatSafeOwner.mword M 64 ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c ∧
    g + calculateMemoryGasCost m.size ≤ G + calculateMemoryGasCost M.size

theorem RetK.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} {v : B256} {e : Nat} (o : Outcome)
    (h : RetK L c M S G v e o) : ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

set_option hygiene false in
/-- An arm of the flag branch that the flag excludes. -/
macro "fbad" : tactic => `(tactic| (
  exfalso
  try simp only [Bool.false_eq_true, Bool.true_eq_true, ↓reduceIte] at h
  first | (onorm at h; done) | vbad | (revert h; decide) | simp at h))

/-- `abi.encodePacked(word, calldata slice)` at `w` (entry 209): the word,
the `n` bytes, a zero word after them; returns the end `w + 32 + n`. -/
theorem copy209_fwd {w n L : Nat} {wd ln pt x : B256} (fork : CoveredFork s.benvStat.fork) (hw : 96 ≤ w)
    (hwd : wd.toNat = w) (hln : ln.toNat = n) (hLb : L ≤ 2^32) (wf : Mem.Wf M) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hwL : w + 64 + n ≤ L)
    (room : S.length ≤ 1000)
    (gas : 400 + 3 * ceilDiv n 32 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (wd :: ln :: pt :: x :: tag :: S) M G) t_4acc_c209
      (RetK L (400 + 3 * ceilDiv n 32) M S G (Nat.toB256 (w + 32 + n)) (w + 64 + n)) := by
  obtain rfl : wd = Nat.toB256 w := by rw [← toB256_toNat wd, hwd]
  obtain rfl : ln = Nat.toB256 n := by rw [← toB256_toNat ln, hln]
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have fp : FlatSafeOwner.mword M 64 = FlatSafeOwner.mword M 64 := rfl
  unfold t_4acc_c209
  fpay 17
  swalk 3
  wr (w)
  fpay 25
  swalk 5
  refine Reaches.cdcopyP (d' := w + 32) (n' := n) (L := L) (by vnum) (by vnum)
    al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mc gc al growc hM topc potc hcm wfc kkc eqc
  have fp := (kkc wf 64 (by omega)).trans fp
  have wf := wfc wf
  clear wfc eqc
  fpay 30
  swalk 7
  wr (w + 32 + n)
  fpay 28
  swalk 4
  refine Reaches.second_eq' (y := Nat.toB256 (w + 32 + n)) (by vlit) ?_
  exact Reaches.ret ⟨_, _, _, rfl, wf, al, by omega, hM, by omega, fp, by omega, by omega⟩

/-- The final `keccak256(0x1901 ‖ domain ‖ body)` (join 53) at the free pointer `R`. -/
theorem join53_fwd {R L : Nat} {A B C D E F H I : B256} (fork : CoveredFork s.benvStat.fork)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : FlatSafeOwner.mword M 64 = Nat.toB256 R)
    (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L) (hR : R + 128 ≤ L) (lo : 128 ≤ R)
    (fin : R ≤ M.size) (room : S.length ≤ 900)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (A :: B :: C :: D :: E :: F :: H :: I :: tag :: S) M G) t_2b98_c53
      (Ret1B L 1000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_2b98_c53
  fpay 30
  fwalk 2
  rdfp
  fwalk 4
  wr (R + 32)
  fpay 25
  fwalk 5
  wr (R + 34)
  fpay 25
  fwalk 5
  wr (R + 66)
  fpay 48
  fwalk 6
  rdfp
  fwalk 6
  wr (R)
  have v0 : FlatSafeOwner.mword Mw R = Nat.toB256 66 := vk.trans (by wv)
  fpay 16
  fwalk 2
  wrfp (R + 98)
  carry v0 R
  fpay 100
  fwalk 1
  rd (R)
  rw [v0]
  fwalk 3
  kc (R + 32) 66 48
  fwalk 10
  exact Reaches.ret ⟨_, _, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega, by omega⟩

/-- The digest's walk (entry 189) with the free pointer at `f`: both arms. -/
theorem digest_fwd {message : Bool} {f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hs : Sign.size s < 2^64) (hsz : (if message then 96 else 384) ≤ Sign.size s)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : FlatSafeOwner.mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 640 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size)
    (room : S.length ≤ 900) (gas : 6000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 (if message then 1 else 0) :: Nat.toB256 (Sign.account s) :: tag :: S) M G) t_2a67_c189
      (Ret1B L 6000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_2a67_c189
  fpay 42
  gwalk 3
  rdfp
  gwalk 4
  wr (f + 32)
  fpay 40
  gwalk 7
  wr (f + 64)
  fpay 38
  gwalk 6
  wr (f + 96)
  fpay 61
  gwalk 7
  rdfp
  gwalk 6
  wr (f)
  have v0 : FlatSafeOwner.mword Mw f = Nat.toB256 96 := vk.trans (by wv)
  fpay 26
  gwalk 2
  wrfp (f + 128)
  carry v0 f
  fpay 106
  gwalk 1
  rd (f)
  rw [v0]
  gwalk 3
  kc (f + 32) 96 48
  gwalk 5
  cases message
  · -- the SafeTx body: the calldata words [64:384] after the type hash
    refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
    swap
    · fbad
    try unfold t_2adb_c189
    fpay 49
    gwalk 7
    refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
      (slice147 fork (by vnum) (by simp at hsz; vnum) (by slen) (by omega)) Leaf2B.ret fun D r run => ?_
    obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
    cases e1
    obtain ⟨_, eq1, -, -⟩ := Sign.cutSlice run
    obtain ⟨rfl, rfl⟩ := pin2 eq1
    clear eq1 run
    have c10 : ceilDiv 320 32 = 10 := by decide
    try unfold t_2b0a_c189
    fpay 59
    gwalk 2
    rdfp
    gwalk 8
    refine Reaches.callRet (j := 209) (g := t_4acc_c209) rfl
      (copy209_fwd (w := f + 160) (n := 320) fork (by omega) (by vnum) (by vnum) hLb wf al hL hM (by omega)
        (by slen) (by omega)) RetK.ret fun D r _ => ?_
    obtain ⟨b2, m2, g2, e2, wf2, al2, gr2, cap2, top2, fp2, hg2, up2⟩ := r
    cases e2
    rw [fp] at fp2
    clear wf al hM hcm fp
    have wf := wf2
    have al := al2
    have hM := cap2
    have hcm := calc_mono hM
    have fp := fp2
    try unfold t_2b1c_c189
    fpay 45
    gwalk 2
    rdfp
    gwalk 6
    wr (f + 128)
    have v1 : FlatSafeOwner.mword Mw (f + 128) = Nat.toB256 352 := vk.trans (by wv)
    fpay 26
    gwalk 2
    wrfp (f + 512)
    carry v1 (f + 128)
    fpay 160
    gwalk 1
    rd (f + 128)
    rw [v1]
    gwalk 3
    kc (f + 160) 352 96
    gwalk 1
    refine Reaches.jump (g := t_2b98_c53) rfl ?_
    refine Reaches.mono (join53_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) fun o h => ?_
    obtain ⟨b3, x3, m3, g3, e3, af3, hg3, up3⟩ := h
    exact ⟨b3, x3, m3, g3, e3, af3.trans (by omega) le_rfl, by omega, by omega⟩
  · -- the SafeMessage body: the calldata word [64:96] after the type hash
    refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
    · fbad
    try unfold t_2b37_c189
    fpay 50
    gwalk 8
    refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
      (slice147 fork (by vnum) (by simp at hsz; vnum) (by slen) (by omega)) Leaf2B.ret fun D r run => ?_
    obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
    cases e1
    obtain ⟨_, eq1, -, -⟩ := Sign.cutSlice run
    obtain ⟨rfl, rfl⟩ := pin2 eq1
    clear eq1 run
    refine Reaches.top_eq (y := Nat.toB256 32) (by vlit) ?_
    try unfold t_2b66_c189
    fpay 38
    gwalk 4
    refine Reaches.callRet (j := 148) (g := t_4812_c148) rfl
      (load148 fork (by slen) (by omega)) Leaf1B.ret fun D r _ => ?_
    obtain ⟨_, _, _, e2, hg2, le2⟩ := r
    cases e2
    try unfold t_2b6f_c189
    fpay 48
    gwalk 3
    rdfp
    gwalk 6
    wr (f + 160)
    fpay 26
    gwalk 2
    wr (f + 192)
    fpay 50
    gwalk 3
    rdfp
    gwalk 6
    wr (f + 128)
    have v1 : FlatSafeOwner.mword Mw (f + 128) = Nat.toB256 64 := vk.trans (by wv)
    fpay 26
    gwalk 2
    wrfp (f + 224)
    carry v1 (f + 128)
    fpay 100
    gwalk 1
    rd (f + 128)
    rw [v1]
    gwalk 3
    kc (f + 160) 64 42
    refine Reaches.mono (join53_fwd fork hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) fun o h => ?_
    obtain ⟨b3, x3, m3, g3, e3, af3, hg3, up3⟩ := h
    exact ⟨b3, x3, m3, g3, e3, af3.trans (by omega) le_rfl, by omega, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
