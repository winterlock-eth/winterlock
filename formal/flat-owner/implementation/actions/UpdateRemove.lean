import FlatV.UpdateDelete
import FlatV.UpdateAdvance
import FlatV.LiveVerify
import FlatV.LiveRetireStore

/-! The deleting branch of `edit` (`next.profile == 0`) from block 10fa to
join 23: the blank-key and empty-possession checks (`deleteGuard`), then
the copy of `next`, `_advance`, the cleared row, dated slot and root mark and
the `Written` event (`clear`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem clearTop' (x : Nat) (hx : x < 2^256) :
    115339776388732929035197660848497720713218148788040405586178452820382218977280 &&& x =
      2^248 * (x / 2^248) := by
  change ((2^8-1) * 2^248) &&& x = _
  rw [Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^248 < 2^8), Nat.mul_comm]

theorem clearLow' (x : Nat) (hx : x < 2^256) :
    115792089237316195423570985008687907852929702298719625575994209400481361428480 &&& x =
      2^128 * (x / 2^128) := by
  change ((2^128-1) * 2^128) &&& x = _
  rw [Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]

set_option hygiene false in
/-- A masked word `0xff..ff (16 bytes) & x` with `x < 2^128`. -/
macro "m128" : tactic => `(tactic| (onorm <;> (try simp only [and128l, mask128, and128, Nat.reducePow]) <;>
  first | rfl | (congr 1; omega)))

set_option maxRecDepth 8192 in
/-- The stores of the deleting branch, from the copy of `next` (block 11c3) to
join 23: `_advance`, the row's five words and its dated word cleared,
`_rootWritten` for row 0, the event. -/
theorem clear {fb f L : Nat} {E x : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (shape : EditShape s)
    (fits : Edit.Fits s 68) (gh : GenesisHashes s b)
    (inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 6000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 400000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ e m g, (∃ c v w, Edit.Advanced s b (sto c s.currentTarget) ∧ Edit.newCount s b < 2^64 ∧
        Edit.RowWords s c v (cdw s 36) (fun _ => 0) 0 0 0 ∧ Edit.DateClear s v w (cdw s 36) ∧
        Edit.RootMark s w e (cdw s 36)) →
      e.logs = b.logs ++ [Edit.deletedLog s] → (∀ z, e.getCode z = b.getCode z) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 400000 →
      Reaches prog s (St e (E :: x :: (args s ++ tag :: S)) m g) t_13d5_c23 P) :
    Reaches prog s (St b (Nat.toB256 fb :: E :: x :: (args s ++ tag :: S)) M G) t_11c3_c20 P := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have dsz := shape.size
  have dh := shape.head
  have ht := shape.target
  simp only [args, List.cons_append, List.nil_append]
  unfold t_11c3_c20
  fpay 51
  cwalk 12
  try onorm
  refine Reaches.third_eq (y := Nat.toB256 s.data.length)
    (by apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega) ?_
  refine Reaches.callRet (j := 132) (g := t_476b_c132) rfl
    (copy (n := s.data.length) fork fits (by omega) dsz hLb wf fp al hL hM (by omega) lo fin (by slen)
      (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, hx1, hsz1, fp1, af1, hg1⟩ := r
  cases e1
  subst hx1
  obtain ⟨m1', g1', eq1, -, key⟩ := Edit.copy (n := 4768) fp run
  clear run
  obtain ⟨kat, -, -⟩ := key ⟨wf, fp, lo, by omega⟩
  have hm1 := St.memory_inj eq1
  have hg1' := St.gas_inj eq1
  rw [St.restack eq1]
  subst hm1 hg1'
  clear eq1
  have fp := fp1
  have wf := af1.wf
  have al := af1.al
  have hM := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono hM
  have fin1 : f + 192 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_11d6_c20
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 133) (g := t_24f3_c133) rfl
    (advance_fwd (ptr := f) (dest := cdw s 36) (f := f + 192) fork hstatic gh ht inc lo (by omega) hLb wf fp al
      hL hM (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨u4, m4, g4, hp, fe, eq2, adv, cnt, log4, code4, -, room4, l4, u4', -⟩ :=
    Edit.advance (n := 0) fork ⟨wf, fp, by omega, by unfold Edit.advanceSpace; omega⟩ ht lo (by omega) kat fits
      run
  clear run
  have hm2 := St.memory_inj eq2
  have hg2' := St.gas_inj eq2
  rw [St.restack eq2]
  subst hm2 hg2'
  clear eq2
  unfold Edit.advanceSpace at u4'
  have fp : mword m2 64 = Nat.toB256 fe := room4.free
  have wf := af2.wf
  have al := af2.al
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  have fin2 : fe ≤ m2.size := by
    have h := af2.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_11db_c20
  fpay 30
  fwalk 8
  wr (0)
  have v0 : mword Mw 0 = Nat.toB256 (cdw s 36) := vk.trans (by m128)
  fpay 22
  fwalk 4
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 3 := vk.trans (by wv)
  fpay 67
  fwalk 3
  kc (0) 64 42
  rw [kec_words v0 v32]
  have hK : mapSlot (cdw s 36) 3 < 2^256 := Hk_lt _
  generalize hKdef : mapSlot (cdw s 36) 3 = K at hK ⊢
  fwalk 2
  refine Reaches.top_eq (y := Nat.toB256 K) rfl ?_
  refine Reaches.second_eq' (y := Nat.toB256 0) rfl ?_
  refine Reaches.sstore fork hstatic (by omega) fun g5 _ _ => ?_
  fpay 25
  fwalk 5
  refine Reaches.top_eq (y := Nat.toB256 (K + 1)) (by wv) ?_
  refine Reaches.second_eq' (y := Nat.toB256 0) rfl ?_
  refine Reaches.sstore fork hstatic (by omega) fun g6 _ _ => ?_
  fpay 22
  fwalk 4
  refine Reaches.top_eq (y := Nat.toB256 (K + 2)) (by wv) ?_
  sl
  fpay 19
  fwalk 3
  have d20 : (K + 2) % 2^256 ≠ K % 2^256 := by omega
  have d21 : (K + 2) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d30 : (K + 3) % 2^256 ≠ K % 2^256 := by omega
  have d31 : (K + 3) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d32 : (K + 3) % 2^256 ≠ (K + 2) % 2^256 := by omega
  refine Reaches.top_eq (y := Nat.toB256 (K + 2)) (by wv) ?_
  refine Reaches.second_eq' (y := Nat.toB256 (2^248 * (sto u4 s.currentTarget (K + 2) / 2^248))) (by
    rw [storv, toNat_toB256', sto_key_mod, sto_afterSstore_ne _ _ _ _ _ d21, sto_afterSstore_ne _ _ _ _ _ d20]
    onorm
    rw [clearTop' _ (sto_lt _ _ _)]
    all_goals (try simp only [Nat.reducePow])) ?_
  refine Reaches.sstore fork hstatic (by omega) fun g7 _ _ => ?_
  fpay 22
  fwalk 4
  refine Reaches.top_eq (y := Nat.toB256 (K + 3)) (by wv) ?_
  sl
  fpay 19
  fwalk 3
  refine Reaches.top_eq (y := Nat.toB256 (K + 3)) (by wv) ?_
  refine Reaches.second_eq' (y := Nat.toB256 (2^128 * (sto u4 s.currentTarget (K + 3) / 2^128))) (by
    rw [storv, toNat_toB256', sto_key_mod, sto_afterSstore_ne _ _ _ _ _ d32, sto_afterSload,
      sto_afterSstore_ne _ _ _ _ _ d31, sto_afterSstore_ne _ _ _ _ _ d30]
    onorm
    rw [clearLow' _ (sto_lt _ _ _)]
    all_goals (try simp only [Nat.reducePow])) ?_
  refine Reaches.sstore fork hstatic (by omega) fun g8 _ _ => ?_
  fpay 28
  fwalk 6
  refine Reaches.top_eq (y := Nat.toB256 (K + 4)) (by wv) ?_
  refine Reaches.second_eq' (y := Nat.toB256 0) rfl ?_
  refine Reaches.sstore fork hstatic (by omega) fun g9 _ _ => ?_
  generalize hv : afterSstore s (afterSstore s (afterSload s (afterSstore s (afterSload s
      (afterSstore s (afterSstore s u4 (Nat.toB256 K) (Nat.toB256 0)) (Nat.toB256 (K + 1)) (Nat.toB256 0))
      (Nat.toB256 (K + 2))) (Nat.toB256 (K + 2)) (Nat.toB256 (2^248 * (sto u4 s.currentTarget (K + 2) / 2^248))))
      (Nat.toB256 (K + 3))) (Nat.toB256 (K + 3)) (Nat.toB256 (2^128 * (sto u4 s.currentTarget (K + 3) / 2^128))))
      (Nat.toB256 (K + 4)) (Nat.toB256 0) = v
  have hcode : (0 : Nat) = Flat.Storage.builtinCode ((fun _ => 0) 0) := by decide
  have rows : Edit.RowWords s u4 v (cdw s 36) (fun _ => 0) 0 0 0 := by
    rw [← hv]
    exact Edit.rowWordsFive (fields := fun _ => 0) (stamp := 0) (e := 0) (epoch := 0) (code := 0) (pv := 0)
      hKdef hK (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
      (by decide) hcode (by simp) (by simp) (by simp)
  fpay 16
  fwalk 2
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 6 := vk.trans (by wv)
  fpay 61
  fwalk 1
  kc (0) 64 42
  rw [kec_words v0 v32]
  fwalk 2
  refine Reaches.top_eq (y := Nat.toB256 (mapSlot (cdw s 36) 6)) rfl ?_
  refine Reaches.second_eq' (y := Nat.toB256 0) rfl ?_
  refine Reaches.sstore fork hstatic (by omega) fun g10 _ _ => ?_
  have date : Edit.DateClear s v (afterSstore s v (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0)) (cdw s 36) := by
    refine ⟨?_, ?_⟩
    · simp only [sto_afterSstore, ↓reduceIte, Nat.zero_mod]
    · intro j hj
      simp only [sto_afterSstore, hj, ↓reduceIte]
  have vlogs : v.logs = u4.logs := by
    rw [← hv]
    simp only [afterSstore_logs, afterSload_logs]
  have vcode : ∀ z, v.getCode z = u4.getCode z := by
    intro z
    rw [← hv]
    simp only [afterSstore_getCode, afterSload_getCode]
  generalize hw : afterSstore s v (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0) = w at date ⊢
  have wlogs : w.logs = u4.logs := by
    rw [← hw, afterSstore_logs, vlogs]
  have wcode : ∀ z, w.getCode z = u4.getCode z := by
    intro z
    rw [← hw, afterSstore_getCode, vcode]
  fpay 26
  fwalk 2
  have wfe := wf
  refine Reaches.branchTo_cases (g := t_12ad_c21) rfl (fun h => ?_) (fun h => ?_)
  · -- row 0: `_rootWritten = true`
    have z : cdw s 36 = 0 := by
      try onorm at h
      simp only [Nat.reducePow, and128] at h ht ⊢
      omega
    try unfold t_1273_c20
    fpay 15
    fwalk 2
    sl
    fpay 25
    fwalk 5
    have pr := Edit.packRoot (sto_lt w s.currentTarget 0)
    simp only [Nat.reducePow] at pr
    refine Reaches.top_eq (y := Nat.toB256 0) rfl ?_
    refine Reaches.second_eq' (y := Nat.toB256 (2^136 * (sto w s.currentTarget 0 / 2^136) +
      (2^128 * 1 + sto w s.currentTarget 0 % 2^128))) (by
        rw [storv]
        onorm
        exact pr) ?_
    refine Reaches.sstore fork hstatic (by omega) fun g11 _ _ => ?_
    refine deleteEvent_fwd fork hstatic fits ht hLb wf fp al hL hM (by omega) (by omega) (by omega) room
      (by omega) fun m g af hg => ?_
    refine k _ _ _ ⟨u4, v, w, adv, cnt, rows, date, ⟨?_, fun j hj => ?_⟩⟩ ?_ ?_
      (af.trans (by omega) (Nat.le_refl _)) (by omega)
    · rw [ite_eq_left z, sto_addLog]
      simp only [sto_afterSstore, ↓reduceIte, Nat.reducePow]
      have := sto_lt w s.currentTarget 0
      simp only [Nat.reducePow] at this
      omega
    · rw [sto_addLog]
      simp only [Nat.reducePow] at hj
      simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, hj, ↓reduceIte]
    · rw [Devm.addLog_logs, afterSstore_logs, afterSload_logs, wlogs, log4]
    · intro z
      rw [Devm.addLog_getCode, afterSstore_getCode, afterSload_getCode, wcode, code4]
  · have z : cdw s 36 ≠ 0 := by
      intro z
      apply h
      rw [z]
      onorm
    refine deleteEvent_fwd fork hstatic fits ht hLb wf fp al hL hM (by omega) (by omega) (by omega) room
      (by omega) fun m g af hg => ?_
    refine k _ _ _ ⟨u4, v, w, adv, cnt, rows, date, ⟨?_, fun j _ => ?_⟩⟩ ?_ ?_
      (af.trans (by omega) (Nat.le_refl _)) (by omega)
    · rw [ite_eq_right z, sto_addLog]
    · rw [sto_addLog]
    · rw [Devm.addLog_logs, wlogs, log4]
    · intro z
      rw [Devm.addLog_getCode, wcode, code4]

set_option maxRecDepth 8192 in
theorem remove {f L : Nat} {E x : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (shape : EditShape s)
    (fits : Edit.Fits s 68) (gh : GenesisHashes s b) (hE : E = 0)
    (blank : Edit.editKeyBytes s = List.replicate 192 0) (none : Edit.sliceLen s 292 = 0)
    (inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 7000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 420000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ e m g, (∃ c v w, Edit.Advanced s b (sto c s.currentTarget) ∧ Edit.newCount s b < 2^64 ∧
        Edit.RowWords s c v (cdw s 36) (fun _ => 0) 0 0 0 ∧ Edit.DateClear s v w (cdw s 36) ∧
        Edit.RootMark s w e (cdw s 36)) →
      e.logs = b.logs ++ [Edit.deletedLog s] → (∀ z, e.getCode z = b.getCode z) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 420000 →
      Reaches prog s (St e (E :: x :: (args s ++ tag :: S)) m g) t_13d5_c23 P) :
    Reaches prog s (St b (E :: x :: (args s ++ tag :: S)) M G) t_10fa_c87 P := by
  have hcm := calc_mono hM
  refine deleteGuard fork fits hE blank none hLb wf fp al hL hM (by omega) lo fin room (by omega) ?_
  intro m1 g1 fp1 fin1 af1 hg1
  have cm1 := calc_mono af1.cap
  refine clear fork hstatic shape fits gh inc hLb af1.wf fp1 af1.al hL af1.cap (by omega) (by omega)
    fin1 room (by omega) ?_
  intro e m g eff logs code af hg
  exact k e m g eff logs code (af.trans af1.grow (Nat.le_refl _)) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
