import FlatV.RecoverEntry
import FlatV.LiveManager
import FlatV.LiveBuiltin
import FlatV.ResetIssuer

/-! `reset`'s body (entry 109) from its first block to `era()`, forward: both
deadlines (`_current(release.deadline)`, then `_current(acceptance.deadline)`),
the issuer row `rowAt(signer)` and, unless its rights are exactly RECOVER,
`_manager(signer)`. Mirrors `Reset.issuer`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- From the body's start to `era()`: both deadlines are open, the issuer's
row is read, and the issuer is a manager unless its rights are RECOVER. -/
theorem issuer {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : ResetShape s) (gh : GenesisHashes s b)
    (relOpen : s.benvStat.time.toNat ≤ Reset.releaseDeadline s)
    (accOpen : s.benvStat.time.toNat ≤ Reset.acceptDeadline s)
    (power : Reset.Power s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 4224 ≤ L) (hf : f + 8192 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 100000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g x y f1, a.state = b.state → After L M m → RowAt m f f1 x y (rowView s b (cdw s 4)) →
      f1 ≤ (mword m 64).toNat → (mword m 64).toNat ≤ f + 17152 → Keeps M m f →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 100000 →
      Reaches prog s (St a (Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) ::
        Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g) t_06c8_c109 P) :
    Reaches prog s (St b (Nat.toB256 (Reset.acceptPos s) :: Nat.toB256 (Reset.releasePos s) ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0682_c109 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have cL := calc_mono (show L - 4224 ≤ L by omega)
  have hs := shape.signer
  have dsz := shape.size
  have rst := shape.releaseStruct
  have ast := shape.acceptStruct
  have hr : Reset.releasePos s < 2^64 := by omega
  have ha : Reset.acceptPos s < 2^64 := by omega
  have rdl : cdw s (Reset.releasePos s) < 2^64 := shape.releaseDeadline
  have adl : cdw s (Reset.acceptPos s) < 2^64 := shape.acceptDeadline
  have rmod : Reset.releasePos s % 2^256 = Reset.releasePos s := Nat.mod_eq_of_lt (by omega)
  have amod : Reset.acceptPos s % 2^256 = Reset.acceptPos s := Nat.mod_eq_of_lt (by omega)
  have relT : s.benvStat.time.toNat ≤ cdw s (Reset.releasePos s % 2^256) % 2^64 := by
    have h : s.benvStat.time.toNat ≤ cdw s (Reset.releasePos s % 2^256) := relOpen
    rw [rmod] at h ⊢
    rw [Nat.mod_eq_of_lt rdl]
    exact h
  have accT : s.benvStat.time.toNat ≤ cdw s (Reset.acceptPos s % 2^256) % 2^64 := by
    have h : s.benvStat.time.toNat ≤ cdw s (Reset.acceptPos s % 2^256) := accOpen
    rw [amod] at h ⊢
    rw [Nat.mod_eq_of_lt adl]
    exact h
  -- `_current(release.deadline)`
  unfold t_0682_c109
  fpay 40
  swalk 8
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Reset.releasePos s) hr rdl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨_, eq1, _⟩ := deadlineArg run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  clear eq1
  try unfold t_0480_c109
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 168) (g := t_16b2_c168) rfl
    (current_fwd fork relT (by slen) (by omega)) Leaf0.ret fun D r run => ?_
  obtain ⟨b2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨_, eq2, _⟩ := currentRun run
  clear run
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sb1
  clear eq2
  -- `_current(acceptance.deadline)`
  try unfold t_0692_c109
  fpay 40
  swalk 8
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Reset.acceptPos s) ha adl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b3, x3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨_, eq3, _⟩ := deadlineArg run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans sb2
  subst hx3
  clear eq3
  try unfold t_0480_c109_1
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 168) (g := t_16b2_c168) rfl
    (current_fwd fork accT (by slen) (by omega)) Leaf0.ret fun D r run => ?_
  obtain ⟨b4, g4, e4, hg4⟩ := r
  cases e4
  obtain ⟨_, eq4, _⟩ := currentRun run
  clear run
  have sb4 : b4.state = b.state := (St.state_inj eq4).trans sb3
  clear eq4
  -- `rowAt(signer)`
  try unfold t_06a2_c109
  fpay 30
  swalk 5
  refine Reaches.callRet (j := 100) (g := t_0aa9_c100) rfl
    (rowAt_fwd (L := L - 4224) fork (by omega) hs (gh.state sb4) wf fp al (by omega) (by omega) (by omega)
      lo (by slen) sz (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b5, x5, m1, g5, e5, af1, hg5⟩ := r
  cases e5
  obtain ⟨a5, mm5, _, x, y, fe, sa5, eq5, at1, room1, flo, fhi, keep1⟩ :=
    rowLookup (n := 0) fork ⟨wf, fp, lo, by omega⟩ hs run
  clear run
  have hx5 := (List.cons.inj (St.stack_inj eq5)).1
  have hm5 := St.memory_inj eq5
  have sb5 : b5.state = b.state := (St.state_inj eq5).trans (sa5.trans sb4)
  subst hx5
  rw [← hm5] at at1 room1 keep1
  clear eq5
  rw [rowView_state sb4] at at1
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have fp1 : mword m1 64 = Nat.toB256 fe := room1.free
  have tn1 : (mword m1 64).toNat = fe := by rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have fin1 : fe ≤ m1.size := by
    have h := af1.fin
    rw [tn1] at h
    exact h
  have wf1 := af1.wf
  have al1 := af1.al
  have cap1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono cap1
  -- `issuer.key.rights != RECOVER`
  try unfold t_06ac_c109
  fpay 59
  swalk 2
  refine Reaches.mread (i' := x) (n := _) (by onorm) rfl al1 (by omega) (by wroom) ?_
  rw [at1.ptr]
  swalk 2
  refine Reaches.mread (i' := y + 160) (n := _) (by onorm; omega) rfl al1 (by omega) (by wroom) ?_
  rw [at1.rights]
  swalk 8
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · -- not RECOVER: `_manager(signer)`
    have mgr : Manager s b5 (Nat.toB256 (cdw s 4)) := by
      rcases power with r32 | m
      · exfalso
        onorm at h
        rw [Nat.and_comm, and_8] at h
        omega
      · exact (Manager.state sb5 _).mpr m
    try unfold t_06c0_c109
    fpay 27
    swalk 3
    refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
      (manager_fwd fork hs (gh.state sb5) mgr hLb wf1 fp1 al1 hL (by omega) (by omega) (by omega) (by omega)
        (by slen) (by omega)) Ret0.ret fun D r run => ?_
    obtain ⟨b6, m2, g6, e6, af2, hg6⟩ := r
    cases e6
    obtain ⟨_, a6, mm6, _, fe2, sa6, eq6, room2, flo2, fhi2, keep2⟩ :=
      manager_check (n := 0) fork hs ⟨wf1, fp1, by omega, by omega⟩ run
    clear run
    have hm6 := St.memory_inj eq6
    have sb6 : b6.state = b.state := (St.state_inj eq6).trans (sa6.trans sb5)
    rw [← hm6] at room2 keep2
    clear eq6
    unfold managerSpace at fhi2
    have fp2 : mword m2 64 = Nat.toB256 fe2 := room2.free
    have tn2 : (mword m2 64).toNat = fe2 := by rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    have cm2 := calc_mono af2.cap
    exact k b6 m2 _ x y fe sb6 (af2.trans gr1 (Nat.le_refl _)) (at1.keep lo keep2) (by omega) (by omega)
      (keep1.thenKeep keep2 flo) (by omega)
  · -- RECOVER: straight to `era()`
    exact k b5 m1 _ x y fe sb5 (af1.trans (Nat.le_refl _) (by omega)) at1 (by omega) (by omega) keep1 (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Recover
