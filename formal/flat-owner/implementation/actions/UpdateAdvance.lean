import FlatV.UpdateHead
import FlatV.EditAdvance
import FlatV.LiveBuiltin
import FlatV.RowEra

/-! Forward walk of `_advance(target, k)` (entry 133): `era()` (112),
`_head(e, target >> 64)` (172, every era and group: UpdateHead), the write
encoder (195) over the head's three words, the target and the key at `ptr`,
its hash, the checked increment of the write count (196) and the two head
stores. The returned head and the storage writes come from the backward
lemma `Edit.advanceFields` applied to the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The checked `uint64` increment (entry 196) of a count that does not wrap. -/
theorem inc_fwd {x : Nat} (fork : CoveredFork s.benvStat.fork) (hx : x % 2^64 + 1 < 2^64)
    (room : S.length ≤ 1000) (gas : 100 ≤ G) :
    Reaches prog s (St b (Nat.toB256 x :: tag :: S) M G) t_4a5c_c196 (Leaf1 M S G 100) := by
  have push := fork.rules_push0
  unfold t_4a5c_c196
  fpay 44
  fwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    have hx' := Nat.mod_lt x (show 0 < 2^64 by decide)
    have e1 : x % 2^256 % 2^64 = x % 2^64 := Nat.mod_mod_of_dvd x (by decide)
    onorm at h
    simp only [Nat.reducePow] at hx' e1 h hx
    try rw [e1] at h
    omega
  · try unfold t_4a7f_c196
    fpay 35
    fwalk 7
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The write encoder of `_advance` (entry 195) for any words: the type, the
head's three words, the target and the six key words read at `r`, at `p`;
returns `p + 352` with the memory below `p` kept. -/
theorem headEncAll_fwd {pp pr z2 z3 z4 z5 t : B256} {p r f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpp : pp = Nat.toB256 p) (hpr : pr = Nat.toB256 r) (hr : r + 192 ≤ p) (r128 : 128 ≤ r) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hp : p + 352 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 800 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (pp :: pr :: z5 :: z4 :: z3 :: z2 :: t :: tag :: S) M G) t_4945_c195
      (RetQ L 800 M S G (p + 352) p (fun _ => True)) := by
  subst hpp hpr
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : ∀ j, j + 32 ≤ p → mword M j = mword M j := fun _ _ => rfl
  unfold t_4945_c195
  fpay 17
  fwalk 3
  wr (p)
  pkeep kp p
  fpay 25
  fwalk 5
  wr (p + 32)
  pkeep kp p
  fpay 31
  fwalk 7
  wr (p + 64)
  pkeep kp p
  fpay 25
  fwalk 5
  wr (p + 96)
  pkeep kp p
  fpay 28
  fwalk 6
  wr (p + 128)
  pkeep kp p
  fpay 43
  fwalk 9
  rd (r)
  fwalk 1
  wr (p + 160)
  pkeep kp p
  fpay 31
  fwalk 3
  rd (r + 32)
  fwalk 3
  wr (p + 192)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (r + 64)
  fwalk 4
  wr (p + 224)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (r + 96)
  fwalk 4
  wr (p + 256)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (r + 128)
  fwalk 4
  wr (p + 288)
  pkeep kp p
  fpay 37
  fwalk 4
  rd (r + 160)
  fwalk 4
  wr (p + 320)
  pkeep kp p
  fpay 51
  fwalk 2
  refine Reaches.jump (g := t_3060_c62) rfl ?_
  try unfold t_3060_c62
  fwalk 10
  exact Reaches.ret ⟨_, _, _, _, rfl, by wv, by omega, After.of wf al (by omega) fp (by omega) (by omega) hM hLb,
    kp, trivial, by omega⟩

/-- `_advance(target, k)` (entry 133) returns, for every era and group (era 1's
untouched group 0 included, by `gh`), when the write count does not wrap
(`inc`, the checked increment). The key is the six words at `ptr`, below the
free pointer `f`. -/
theorem advance_fwd {ptr dest f L : Nat} (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false)
    (gh : GenesisHashes s b) (ht : dest < 2^128) (inc : (Edit.headOf s b dest).writes + 1 < 2^64)
    (lower : 128 ≤ ptr) (outside : ptr + 192 ≤ f)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 4768 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 870)
    (gas : 75000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M G) t_24f3_c133
      (Ret1 L 75000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  have hb := Edit.headOf_bounds s b dest
  unfold t_24f3_c133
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
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, sa1, eq1⟩ := eraRun fork run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  subst hx
  clear eq1 run
  try unfold t_2517_c133
  fpay 54
  fwalk 13
  refine Reaches.second_eq' (y := Nat.toB256 (dest / 2^64 % 2^64))
    (by onorm) ?_
  refine Reaches.callRet (j := 172) (g := t_21b3_c172) rfl
    (headAll_known fork (gh.state sb1) (eraWord_pos _).2 (Nat.mod_lt _ (by decide)) hLb wf fp al hL hM
      (by omega) (by omega) (by omega) (by slen) (by omega)) RetHead.ret fun D q _ => ?_
  obtain ⟨b2, hp, m2, g2, fe, e2, sb2, af2, hin, fp2, l2, u2, k2, hg2⟩ := q
  cases e2
  have hh : headWords (sto b1 s.currentTarget) (genesisMaterial s b1) (eraWord (sto b s.currentTarget))
      (dest / 2^64 % 2^64) = Edit.headOf s b dest := by
    rw [sto_state sb1, genesisMaterial_state sb1]
    rfl
  rw [hh] at hin
  have hl := hin.lo
  have hhi := hin.hi
  have w64 := hin.writes
  have wf := af2.wf
  have fp := fp2
  have al := af2.al
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  have fin2 : fe ≤ m2.size := by
    have h := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_2532_c133
  fpay 102
  fwalk 2
  rd (hp)
  fwalk 4
  rd (hp + 32)
  fwalk 4
  rd (hp + 64)
  fwalk 1
  rdfp
  fwalk 14
  refine Reaches.callRet (j := 195) (g := t_4945_c195) rfl
    (headEncAll_fwd (p := fe + 32) (r := ptr) fork (by wnorm) rfl (by omega) lower hLb wf fp al hL hM
      (by omega) (by omega) fin2 (by slen) (by omega)) RetQ.ret fun D q _ => ?_
  obtain ⟨_, _, m3, g3, e3, hx3, top3, af3, kp3, _, hg3⟩ := q
  cases e3
  subst hx3
  have fp := (kp3 64 (by omega)).trans fp
  replace w64 := (kp3 (hp + 64) (by omega)).trans w64
  have wf := af3.wf
  have al := af3.al
  have hM := af3.cap
  have gr3 := af3.grow
  have hcm := calc_mono hM
  try unfold t_2576_c133
  fpay 38
  fwalk 3
  rdfp
  fwalk 6
  wr (fe)
  have v0 : mword Mw fe = Nat.toB256 352 := vk.trans (by wnorm)
  carry w64 (hp + 64)
  fpay 16
  fwalk 2
  wrfp (fe + 384)
  carry v0 fe
  carry w64 (hp + 64)
  fpay 136
  fwalk 1
  rd (fe)
  rw [v0]
  fwalk 7
  kc (fe + 32) 352 96
  fwalk 1
  wr (hp)
  carry w64 (hp + 64)
  fpay 42
  fwalk 3
  rd (hp + 64)
  rw [w64]
  fwalk 4
  refine Reaches.callRet (j := 196) (g := t_4a5c_c196) rfl
    (inc_fwd fork (by rw [Nat.mod_eq_of_lt hb.2.2]; exact inc) (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, g4, e4, hg4⟩ := q
  cases e4
  try unfold t_25bf_c133
  fpay 29
  fwalk 7
  wr (hp + 64)
  fpay 27
  fwalk 6
  wr (0)
  fpay 22
  fwalk 4
  wr (32)
  fpay 73
  fwalk 3
  kc (0) 64 42
  fwalk 4
  wr (0)
  fpay 16
  fwalk 2
  wr (32)
  fpay 70
  fwalk 3
  kc (0) 64 42
  fwalk 1
  rd (hp)
  fwalk 1
  refine Reaches.sstore fork hstatic (by omega) fun g5 _ _ => ?_
  fpay 37
  fwalk 3
  rd (hp + 32)
  fwalk 5
  sl
  fpay 81
  fwalk 3
  rd (hp + 64)
  fwalk 19
  refine Reaches.sstore fork hstatic (by omega) fun g6 _ _ => ?_
  fpay 30
  fwalk 5
  ret1

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.inc_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.headEncAll_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.advance_fwd
