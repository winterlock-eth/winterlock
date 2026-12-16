import FlatV.LiveStatement
import FlatV.LiveHead
import FlatV.DigestMemory

/-! Forward walks of `_statement(op, signer, body)` (entry 128), the body
hash in front of it (165), `head(group)` (89) and
`retireDigest(signer, group, deadline)` (105), for a signer row that is not
era 1's genesis row and a group head that is not era 1's group 0. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_statement(op, signer, body)`: the signer's row (for its stamp), then
`_statementOf`, under any caller stack of up to 26 words. -/
theorem statementAny_fwd {body op : B256} {zN f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op.toNat < 7) (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 992 ≤ L) (hf : f + 4448 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 26)
    (gas : 38000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (body :: Nat.toB256 zN :: op :: tag :: S) M G) t_1d05_c128 (Ret1 L 38000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  obtain ⟨K, hK⟩ : ∃ K, L = K + 992 := ⟨L - 992, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold t_1d05_c128
  fpay 39
  fwalk 8
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := K) fork (by omega) hz gh wf fp al (by omega) (by omega) (by omega) lo (by slen)
      (by omega) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, x, y, fe, sa1, eq1, at1, room1, flo, fhi, keep1⟩ :=
    rowLookup (n := 0) fork ⟨wf, fp, lo, by omega⟩ hz run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  clear eq1 run
  have fp1 : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have cap1 := af1.cap
  have cm1 := calc_mono cap1
  have xl := at1.lo
  have xh := at1.hi
  have al1 := af1.al
  try unfold t_1d14_c128
  fpay 34
  fwalk 3
  refine Reaches.mread (i' := x + 32) (n := _) (by onorm; omega) rfl al1 (by omega) (by wroom) ?_
  fwalk 2
  refine Reaches.callRet (j := 192) (g := t_37b5_c192) rfl
    (statementOf_fwd fork hop hLb room1.wf fp1 al1 hL (by omega) (by omega) (by omega) fin1 (by slen)
      (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0979_c10
  fpay 33
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by have := af1.grow; omega) (Nat.le_refl _), by omega⟩

/-- `statementAny_fwd` for memory already holding the free pointer's word, under
any caller stack of up to 26 words. -/
theorem statementWide_fwd {body op : B256} {zN f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op.toNat < 7) (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 992 ≤ L) (hf : f + 4448 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 26)
    (gas : 38000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (body :: Nat.toB256 zN :: op :: tag :: S) M G) t_1d05_c128 (Ret1 L 38000 M S G) :=
  statementAny_fwd (big := by omega) fork hop hz gh hLb wf fp al hL hM hf lo room gas

/-- `statementAny_fwd` for memory already holding the free pointer's word. -/
theorem statement_fwd {body op : B256} {zN f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hop : op.toNat < 7) (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 992 ≤ L) (hf : f + 4448 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 18)
    (gas : 38000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (body :: Nat.toB256 zN :: op :: tag :: S) M G) t_1d05_c128 (Ret1 L 38000 M S G) :=
  statementAny_fwd (big := by omega) fork hop hz gh hLb wf fp al hL hM hf lo (by omega) gas

/-- The body hash of a three-word encoding at `f+32`, then `_statement`. -/
theorem body_fwd {op pv : B256} {zN f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpv : pv = Nat.toB256 (f + 128)) (hop : op.toNat < 7) (hz : zN < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 992 ≤ L) (hf : f + 4576 ≤ L) (lo : 128 ≤ f) (fin : f + 128 ≤ M.size)
    (room : S.length ≤ 18)
    (gas : 39000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pv :: Nat.toB256 zN :: op :: tag :: S) M G) t_0a07_c165 (Ret1 L 39000 M S G) := by
  subst hpv
  have push := fork.rules_push0
  have hMb := hM
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  unfold t_0a07_c165
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (f)
  have s1 : Mw.size ≤ M.size := by omega
  clear top
  have v0 : mword Mw f = Nat.toB256 96 := vk.trans (by wv)
  fpay 16
  fwalk 2
  wrfpt (f + 128)
  have s2 : Mw.size ≤ M.size := by omega
  clear top
  carry v0 f
  fpay 365
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 96 48
  fwalk 1
  refine Reaches.jump (g := t_1d05_c128) rfl ?_
  exact Reaches.mono (statement_fwd fork hop hz gh hLb wf fp al hL (by omega) (by omega) (by omega)
    (by omega) (by slen) (by omega)) fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

/-- `head(group)`: a zeroed head at `f`, `era()`, then `_head`. -/
theorem headPubAny_fwd {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (ng : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 990)
    (gas : 11000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89 (Ret1 L 11000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_0f90_c89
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
  fpay 28
  fwalk 6
  wr (f + 64)
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, sa1, eq1⟩ := eraRun fork run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  clear eq1 run
  try unfold t_0fb7_c89
  fpay 25
  fwalk 3
  refine Reaches.callRet (j := 172) (g := t_21b3_c172) rfl
    (headAny_fwd fork (eraWord_pos _).2 hg ng hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0a22_c11
  fpay 29
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `headPubAny_fwd` for memory already holding the free pointer's word. -/
theorem headPub_fwd {gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (ng : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 288 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 11000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: tag :: S) M G) t_0f90_c89 (Ret1 L 11000 M S G) :=
  headPubAny_fwd (big := by omega) fork hg ng hLb wf fp al hL hM hf lo room gas

/-- `retireDigest(signer, group, deadline)`. -/
theorem retireDigestAny_fwd {dl gN zN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (hz : zN < 2^128) (gh : GenesisHashes s b)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 4576 ≤ L) (hf : f + 4864 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 12)
    (gas : 52000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 gN :: Nat.toB256 zN :: tag :: S) M G) t_0a28_c105
      (Ret1 L 52000 M S G) := by
  have push := fork.rules_push0
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  obtain ⟨K, hK⟩ : ∃ K, L = K + 4576 := ⟨L - 4576, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold t_0a28_c105
  fpay 42
  fwalk 9
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPubAny_fwd (L := K) fork hg ngh (by omega) wf fp al (by omega) (by omega) (by omega) lo big (by slen)
      (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, flo, fhi, keep1⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run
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
  try unfold t_0a39_c105
  fpay 65
  fwalk 3
  refine Reaches.mread (i' := hp + 32) (n := _) (by onorm; omega) rfl al (by omega) (by wroom) ?_
  fwalk 2
  rdfp
  fwalk 12
  wrt (fe + 32)
  have s1 : Mw.size ≤ K + 128 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 64)
  have s2 : Mw.size ≤ K + 160 := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (fe + 96)
  have s3 : Mw.size ≤ K + 192 := by omega
  clear top
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body_fwd fork (by wv) (by decide) hz gh
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0979_c10
  fpay 33
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `retireDigestAny_fwd` for memory already holding the free pointer's word. -/
theorem retireDigest_fwd {dl gN zN f L : Nat} (fork : CoveredFork s.benvStat.fork) (hg : gN < 2^64)
    (hz : zN < 2^128) (gh : GenesisHashes s b)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 4576 ≤ L) (hf : f + 4864 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 12)
    (gas : 52000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 gN :: Nat.toB256 zN :: tag :: S) M G) t_0a28_c105
      (Ret1 L 52000 M S G) :=
  retireDigestAny_fwd (big := by omega) fork hg hz gh ngh hLb wf fp al hL hM hf lo room gas

end Blanc.Lift.FlatSafeOwner.Live
