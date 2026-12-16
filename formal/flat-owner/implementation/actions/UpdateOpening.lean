import FlatV.UpdateEntry
import FlatV.LiveRetireCheck
import FlatV.EditRows

/-! `edit`'s body (entry 87) from its start to the call of `_allowed`:
`grant.deadline` (88) and `_current` (168), `rowAt(signer)` and
`rowAt(target)` (100) and the target's emptiness flag. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The target is empty: its current row's stamp is zero (`ISZERO` of the stamp word). -/
abbrev emptyFlag (s : Sevm) (b : Devm) : B256 := Nat.toB256 (Edit.lookup s b 36).stamp =? 0

theorem emptyFlag_state {a : Devm} (h : a.state = b.state) : emptyFlag s a = emptyFlag s b := by
  unfold emptyFlag
  rw [Edit.lookup_state h]

set_option maxRecDepth 8192 in
/-- From the body's start to the `_allowed` call: the grant's deadline has not
passed, and both rows are read. The issuer's row stays in memory below `fe`. -/
theorem opening {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : EditShape s) (gh : GenesisHashes s b)
    (now : s.benvStat.time.toNat ≤ cdw s (Edit.grantPos s))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 20000 ≤ L) (hf : f + 20000 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 60000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g x y fe f', a.state = b.state → RowAt m f fe x y (Edit.lookup s b 4) → fe ≤ f' →
      mword m 64 = Nat.toB256 f' → f' ≤ m.size → f' ≤ f + 16384 → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 60000 →
      Reaches prog s (St a (Nat.toB256 0x230c :: emptyFlag s b :: Nat.toB256 68 :: Nat.toB256 y ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: Nat.toB256 0x10c9 :: emptyFlag s b :: Nat.toB256 x ::
        (args s ++ tag :: S)) m g) (.callNext 169 t_10c9_c87) P) :
    Reaches prog s (St b (args s ++ tag :: S) M G) t_108a_c87 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hgp : Edit.grantPos s < 2^64 := by have := shape.grant; omega
  have cL1 := calc_mono (show L - 8192 ≤ L by omega)
  have cL2 := calc_mono (show L - 4096 ≤ L by omega)
  have dl := shape.deadline
  have hs := shape.signer
  have ht := shape.target
  simp only [args, List.cons_append, List.nil_append]
  unfold t_108a_c87
  fpay 40
  swalk 8
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Edit.grantPos s) (by omega) dl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := deadlineArg run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  clear eq1
  try unfold t_0480_c87
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 168) (g := t_16b2_c168) rfl
    (current_fwd (t := cdw s (Edit.grantPos s % 2^256)) fork
      (by rw [Nat.mod_eq_of_lt (by omega : Edit.grantPos s < 2^256), Nat.mod_eq_of_lt dl]; exact now)
      (by slen) (by omega)) Leaf0.ret fun D r run => ?_
  obtain ⟨b2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, _⟩ := currentRun run
  clear run
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sb1
  clear eq2
  try unfold t_109a_c87
  fpay 30
  swalk 5
  -- rowAt(signer)
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 8192) fork (by omega) hs (gh.state sb2) wf fp al (by omega) (by omega) (by omega) lo
      (by slen) sz (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b3, x3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  obtain ⟨a3, mm3, gg3, x, y, fe, sa3, eq3, at1, room3, flo3, fhi3, keep3⟩ :=
    rowLookup (n := 0) fork ⟨wf, fp, lo, by omega⟩ hs run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have hm3 := St.memory_inj eq3
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans (sa3.trans sb2)
  subst hx3
  rw [← hm3] at at1 room3 keep3
  rw [rowView_state sb2] at at1
  clear eq3
  have fp3 : mword m3 64 = Nat.toB256 fe := room3.free
  have fin3 : fe ≤ m3.size := by
    have h := af3.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have cm3 := calc_mono af3.cap
  have cap3 := af3.cap
  have gr3 := af3.grow
  have wf3 := af3.wf
  have al3 := af3.al
  try unfold t_10a4_c87
  fpay 35
  swalk 7
  -- rowAt(target)
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 4096) fork (by omega) ht (gh.state sb3) wf3 fp3 al3 (by omega)
      (Nat.le_trans cap3 (Nat.sub_le_sub_left (by decide) L))
      (by omega) (by omega) (by slen) (by have := af3.grow; omega) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b4, x4, m4, g4, e4, af4, hg4⟩ := r
  cases e4
  obtain ⟨a4, mm4, gg4, x2, y2, fe2, sa4, eq4, at2, room4, flo4, fhi4, keep4⟩ :=
    rowLookup (n := 0) fork ⟨wf3, fp3, by omega, by omega⟩ ht run
  clear run
  have hx4 := (List.cons.inj (St.stack_inj eq4)).1
  have hm4 := St.memory_inj eq4
  have sb4 : b4.state = b.state := (St.state_inj eq4).trans (sa4.trans sb3)
  subst hx4
  rw [← hm4] at at2 room4 keep4
  rw [rowView_state sb3] at at2
  clear eq4
  have at1' := at1.keep lo keep4
  have fp4 : mword m4 64 = Nat.toB256 fe2 := room4.free
  have cm4 := calc_mono af4.cap
  have al4 := af4.al
  have x2l := at2.lo
  have x2h := at2.hi
  have xl := at1'.lo
  have xh := at1'.hi
  have yl := at1'.qlo
  have yh := at1'.qhi
  have fin4 : fe2 ≤ m4.size := by
    have h := af4.fin
    rw [fp4, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_10b0_c87
  fpay 72
  swalk 3
  refine Reaches.mread (i' := x2 + 32) (n := _) (by onorm <;> omega) rfl al4 (by omega) (by wroom) ?_
  rw [at2.stamp]
  swalk 1
  refine Reaches.mread (i' := x) (n := _) (by onorm <;> omega) rfl al4 (by omega) (by wroom) ?_
  rw [at1'.ptr]
  swalk 13
  exact k _ _ _ x y fe fe2 sb4 at1' (by omega) fp4 fin4 (by omega)
    (af4.trans (by have := af3.grow; omega) (by omega)) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
