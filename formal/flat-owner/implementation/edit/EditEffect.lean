import FlatV.EditProof

/-! The storage effect of an edit outside the target row: the group head advances, slot 0 changes
only by `_rootWritten` (row 0), and every other word is kept. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm}

/-- The head slot `_advance` writes, as of the call. -/
def headWord (s : Sevm) (b : Devm) := installHead (cdw s 36) (sto b s.currentTarget)

/-- The row's five words and its dated history slot. -/
def rowWrites (s : Sevm) : List Nat :=
  let K := mapSlot (cdw s 36) 3
  [K, K+1, K+2, K+3, K+4, mapSlot (cdw s 36) 6]

/-- A word no edit step writes: not the target group's two head words, not the row's five words,
not its dated history slot, and not slot 0 when the target is row 0. -/
def Untouched (s : Sevm) (b : Devm) (j : Nat) : Prop :=
  j % 2^256 ≠ headWord s b % 2^256 ∧ j % 2^256 ≠ (headWord s b + 1) % 2^256 ∧
  (∀ x ∈ rowWrites s, j % 2^256 ≠ x % 2^256) ∧ (cdw s 36 = 0 → j % 2^256 ≠ 0)

/-- No collision among the written slots: the head words, the row words, the dated slot,
slot 0 (era, creation, `_rootWritten`) and slot 1. -/
structure Separated (s : Sevm) (b : Devm) : Prop where
  low : ∀ x ∈ [headWord s b, headWord s b + 1] ++ rowWrites s, x % 2^256 ≠ 0 ∧ x % 2^256 ≠ 1
  head : ∀ i < 2, ∀ x ∈ rowWrites s, (headWord s b + i) % 2^256 ≠ x % 2^256
  row : ∀ j < 5, (mapSlot (cdw s 36) 3 + j) % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256

/-- Slot 0 after the edit: `_rootWritten` set when the target is row 0. -/
def markedSlot0 (s : Sevm) (w : Nat → Nat) : Nat :=
  if cdw s 36 = 0 then 2^136 * (w 0 / 2^136) + (2^128 * 1 + w 0 % 2^128) else w 0

structure HeadEffect (s : Sevm) (b d : Devm) : Prop where
  slot0 : sto d s.currentTarget 0 = markedSlot0 s (sto b s.currentTarget)
  plan : sto d s.currentTarget 1 = sto b s.currentTarget 1
  head : ∃ o, Alike o b ∧
    sto d s.currentTarget (headWord s b) = writeHash s o ∧
    sto d s.currentTarget (headWord s b + 1) % 2^64 = oldEpoch s o ∧
    sto d s.currentTarget (headWord s b + 1) / 2^64 % 2^64 = newCount s o
  frame : ∀ j, Untouched s b j → sto d s.currentTarget j = sto b s.currentTarget j

theorem eraWord_marked (s : Sevm) (w : Nat → Nat) :
    eraWord (fun j => if j = 0 then markedSlot0 s w else w j) = eraWord w := by
  unfold eraWord markedSlot0
  simp only [↓reduceIte]
  split <;> [skip; rfl]
  have : (2^136 * (w 0 / 2^136) + (2^128 * 1 + w 0 % 2^128)) % 2^64 = w 0 % 2^64 := by omega
  rw [this]

theorem HeadEffect.era_eq (h : HeadEffect s b d) :
    eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := by
  unfold eraWord
  rw [h.slot0]
  unfold markedSlot0
  split
  · have := sto_lt b s.currentTarget 0
    have e : (2^136 * (sto b s.currentTarget 0 / 2^136) + (2^128 * 1 + sto b s.currentTarget 0 % 2^128)) % 2^64 =
      sto b s.currentTarget 0 % 2^64 := by omega
    rw [e]
  · rfl

/-- The low 128 bits of slot 0 (era and creation) are kept. -/
theorem HeadEffect.low_eq (h : HeadEffect s b d) :
    sto d s.currentTarget 0 % 2^128 = sto b s.currentTarget 0 % 2^128 := by
  rw [h.slot0]
  unfold markedSlot0
  split
  · omega
  · rfl

private theorem sto_key (u : Devm) (a : Adr) (j : Nat) : sto u a j = sto u a (j % 2^256) := by
  unfold sto
  rw [toB256_mod]

theorem RootMark.frame {v u : Devm} {t j : Nat} (h : RootMark s v u t) (hj : t = 0 → j % 2^256 ≠ 0) :
    sto u s.currentTarget j = sto v s.currentTarget j := by
  by_cases z : j % 2^256 = 0
  · have t0 : t ≠ 0 := fun e => hj e z
    rw [sto_key u, sto_key v, z, h.slot0, ite_eq_right t0]
  · exact h.other j z

/-- The common shape of both branches after `_advance`. -/
private theorem effect {o c v d : Devm} (al : Alike o b) (sep : Separated s b)
    (hu : Advanced s o (sto c s.currentTarget))
    (rows : ∀ j, (∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256) →
      sto v s.currentTarget j = sto c s.currentTarget j)
    (late : ∀ j, (cdw s 36 = 0 → j % 2^256 ≠ 0) → j % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 →
      sto d s.currentTarget j = sto v s.currentTarget j)
    (zero : sto d s.currentTarget 0 = markedSlot0 s (sto v s.currentTarget)) :
    HeadEffect s b d := by
  have so : sto o s.currentTarget = sto b s.currentTarget := al.sto
  have hk : installHead (cdw s 36) (sto o s.currentTarget) = headWord s b := by
    unfold headWord
    rw [so]
  have low := sep.low
  have head := sep.head
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rowWrites] at low head
  obtain ⟨⟨k0,k1⟩,⟨l0,l1⟩,⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩,⟨d0,d1⟩,⟨e0,e1⟩,⟨f0,f1⟩⟩ := low
  have row : ∀ i < 2, ∀ j < 5, (headWord s b + i) % 2^256 ≠ (mapSlot (cdw s 36) 3 + j) % 2^256 := by
    intro i hi j hj
    obtain ⟨g0,g1,g2,g3,g4,_⟩ := head i hi
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  have date : ∀ i < 2, (headWord s b + i) % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 := fun i hi => (head i hi).2.2.2.2.2
  -- words of `c` outside the head equal `b`'s
  have hc : ∀ j, j % 2^256 ≠ headWord s b % 2^256 → j % 2^256 ≠ (headWord s b + 1) % 2^256 →
      sto c s.currentTarget j = sto b s.currentTarget j := by
    intro j x y
    rw [← so]
    exact hu.other j (by rw [hk]; exact x) (by rw [hk]; exact y)
  -- a slot outside the row, the dated slot and slot 0 (for row 0) keeps `c`'s word
  have keep : ∀ j, (∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256) →
      (cdw s 36 = 0 → j % 2^256 ≠ 0) → j % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 →
      sto d s.currentTarget j = sto c s.currentTarget j := fun j r z t => (late j z t).trans (rows j r)
  have zero_row : ∀ i, i < 5 → 0 % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using fun e => a0 e.symm
    · exact fun e => b0 e.symm
    · exact fun e => c0 e.symm
    · exact fun e => d0 e.symm
    · exact fun e => e0 e.symm
  have one_row : ∀ i, i < 5 → 1 % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using fun e => a1 e.symm
    · exact fun e => b1 e.symm
    · exact fun e => c1 e.symm
    · exact fun e => d1 e.symm
    · exact fun e => e1 e.symm
  refine ⟨?_, ?_, ⟨o, al, ?_, ?_, ?_⟩, ?_⟩
  · rw [zero]
    unfold markedSlot0
    rw [rows 0 zero_row, hc 0 (fun e => k0 e.symm) (fun e => l0 e.symm)]
  · rw [keep 1 one_row (fun _ => by decide) (fun e => f1 e.symm), hc 1 (fun e => k1 e.symm) (fun e => l1 e.symm)]
  · have r := keep (headWord s b) (row 0 (by decide)) (fun _ => k0) (by simpa using date 0 (by decide))
    rw [r, ← hk]
    exact hu.digest
  · have r := keep (headWord s b + 1) (row 1 (by decide)) (fun _ => l0) (date 1 (by decide))
    rw [r, ← hk]
    exact hu.epoch
  · have r := keep (headWord s b + 1) (row 1 (by decide)) (fun _ => l0) (date 1 (by decide))
    rw [r, ← hk]
    exact hu.count
  · intro j ⟨x, y, r, z⟩
    simp only [rowWrites, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := r
    have rj : ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · simpa using r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
    rw [keep j rj z r5, hc j x y]

theorem Removed.head {o : Devm} (h : Removed s b o d) (sep : Separated s b) : HeadEffect s b d := by
  obtain ⟨c, v, w, adv, _, rows, date, root⟩ := h.change
  refine effect h.alike sep adv rows.other (fun j z t => (root.frame z).trans (date.other j t)) ?_
  rw [root.slot0]
  unfold markedSlot0
  have dz : sto w s.currentTarget 0 = sto v s.currentTarget 0 :=
    date.other 0 (by have := (sep.low (mapSlot (cdw s 36) 6) (by simp [rowWrites])).1; exact fun e => this e.symm)
  rw [dz]

theorem Applied.head {o : Devm} (h : Applied s b o d) (sep : Separated s b) : HeadEffect s b d := by
  obtain ⟨c, v, w, hu, _, _, rows, root, date, _, _, _⟩ := h.install
  refine effect h.alike sep hu rows.other (fun j z t => (date.other j t).trans (root.frame z)) ?_
  rw [date.other 0 (by have := (sep.low (mapSlot (cdw s 36) 6) (by simp [rowWrites])).1; exact fun e => this e.symm),
    root.slot0]
  rfl

/-- The group head advances by one write over the head `_advance` read, slot 0 changes only by
`_rootWritten` for row 0, slot 1 is kept, and so is every other word outside the row. -/
theorem edit_head (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (run : Exec 0 s b (.ok d)) : HeadEffect s b d := by
  by_cases zero : keyWord s 68 0 = 0
  · obtain ⟨o, r⟩ := edit_delete image fresh fork sel zero run
    exact r.head sep
  · obtain ⟨o, r⟩ := edit_path image fresh fork sel zero run
    exact r.head sep

theorem eraWord_ne_zero (w : Nat → Nat) : eraWord w ≠ 0 := by
  unfold eraWord
  split <;> omega

/-- After a removal the target reads back blank: its era field is cleared, so `rowAt` cannot
take it as live; the computed genesis row is off since `_rootWritten` is set for row 0. No slot
separation is needed. -/
theorem Removed.blank {o : Devm} (h : Removed s b o d) (ht : cdw s 36 < 2^128) :
    lookup s d 36 = FlatSafeOwner.blank := by
  obtain ⟨c, v, w, _, _, rows, date, root⟩ := h.change
  have tm : cdw s 36 % 2^128 = cdw s 36 := Nat.mod_eq_of_lt ht
  have hg : ¬ genesisFlag (sto d s.currentTarget) (cdw s 36) (eraWord (sto d s.currentTarget)) := by
    rintro ⟨z, _, bit⟩
    have t0 : cdw s 36 = 0 := by rw [tm] at z; exact z
    have s0 := root.slot0
    rw [ite_eq_left t0] at s0
    rw [s0] at bit
    have := sto_lt w s.currentTarget 0
    omega
  have e0 := congrArg RowData.era rows.row
  simp only [loadData] at e0
  -- the era word is zero after the row writes, the dated slot and `_rootWritten`, whatever
  -- slots coincide: the dated slot is cleared and `_rootWritten` keeps the low 128 bits
  have ew : sto w s.currentTarget (mapSlot (cdw s 36) 3 + 3) % 2^64 = 0 := by
    by_cases hD : (mapSlot (cdw s 36) 3 + 3) % 2^256 = mapSlot (cdw s 36) 6 % 2^256
    · rw [sto_key w, hD, ← sto_key w, date.root]
      rfl
    · rw [date.other _ hD]
      exact e0
  have era : sto d s.currentTarget (mapSlot (cdw s 36) 3 + 3) % 2^64 = 0 := by
    by_cases h0 : cdw s 36 = 0 ∧ (mapSlot (cdw s 36) 3 + 3) % 2^256 = 0
    · have s0 := root.slot0
      rw [ite_eq_left h0.1] at s0
      have k0 : sto w s.currentTarget 0 = sto w s.currentTarget (mapSlot (cdw s 36) 3 + 3) := by
        rw [sto_key w _ (mapSlot (cdw s 36) 3 + 3), h0.2]
      rw [sto_key d, h0.2, s0, k0]
      omega
    · rw [root.frame (fun t0 z => h0 ⟨t0, z⟩)]
      exact ew
  unfold lookup rowView rawRow
  dsimp only
  rw [ite_eq_right hg, tm, ite_eq_right]
  rintro ⟨e, _⟩
  simp only [loadData] at e
  have := eraWord_ne_zero (sto d s.currentTarget)
  omega

/-- A removal leaves the target blank, so the survivor is another row; when the signer is not the
target it holds MANAGE (the delegation path needs an empty target). -/
theorem edit_delete_blank (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) :
    lookup s d 36 = FlatSafeOwner.blank ∧ cdw s 324 ≠ cdw s 36 ∧
      (cdw s 4 ≠ cdw s 36 → (lookup s b 4).rights &&& 1 ≠ 0) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _, _, _, _, _⟩ := dispatchFull image fresh sel run
  obtain ⟨o, r⟩ := edit_delete image fresh fork sel zero run
  have bl := r.blank ht
  refine ⟨bl, fun same => ?_, fun other => ?_⟩
  · have surv := edit_survivor image fresh fork sel run
    unfold Survivor Manager at surv
    have e : (Nat.toB256 (cdw s 324)).toNat = cdw s 36 := by
      rw [toNat_toB256', same]
      omega
    rw [e] at surv
    have r1 := surv.1
    unfold lookup at bl
    rw [bl] at r1
    simp [FlatSafeOwner.blank] at r1
  · have al := edit_permission image fresh fork sel run
    unfold Allowed at al
    dsimp only at al
    rw [ite_eq_right other] at al
    rcases al with m | ⟨_, z, _⟩
    · exact m
    · exact (r.occupied z).elim

theorem eraWord_lt (w : Nat → Nat) : eraWord w < 2^64 := by
  unfold eraWord
  split <;> omega

/-- The row an installation leaves at the target: the submitted words, the stamp `_install`
computed over the advanced head `c` and the head `o` it read, the current era and the epoch. -/
def liveRow (s : Sevm) (b c o : Devm) : RowData :=
  ⟨keyWord s 68 0, keyWord s 68 32, keyWord s 68 64, keyWord s 68 96, keyWord s 68 128, keyWord s 68 160,
    installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
      (factHash 1 (lookup s b 4).id) (acceptance s),
    eraWord (sto b s.currentTarget), (headOf s o (cdw s 36)).epoch⟩

/-- What an installation leaves: the head effect, and for the head `o` that `_install` read
and the advanced state `c`, the logs, the live target row with its nonzero stamp, and the
dated history slot. -/
structure LiveEdit (s : Sevm) (b d : Devm) : Prop where
  head : HeadEffect s b d
  live : ∃ o c, Alike o b ∧
    d.logs = b.logs ++ installLogs s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
      (factHash 1 (lookup s b 4).id) (acceptance s) ∧
    lookup s d 36 = liveRow s b c o ∧ (liveRow s b c o).stamp ≠ 0 ∧
    sto d s.currentTarget (mapSlot (cdw s 36) 6) =
      dateHash (historyOf s o (cdw s 4)) (liveRow s b c o).stamp s.benvStat.time.toNat ∧
    sto d s.currentTarget (mapSlot (cdw s 36) 6) ≠ 0 ∧
    sto c s.currentTarget 0 = sto b s.currentTarget 0 ∧ sto c s.currentTarget 1 = sto b s.currentTarget 1 ∧
    (∀ x, (b.getCode x).toList ≠ [] → c.getCode x = b.getCode x) ∧ (∀ x, c.getCode x = o.getCode x)

theorem Applied.live {o : Devm} (h : Applied s b o d) (sep : Separated s b) (ht : cdw s 36 < 2^128) :
    LiveEdit s b d := by
  have eff := h.head sep
  obtain ⟨c, v, w, hu, _, snz, rows, root, date, logs, _, ccode⟩ := h.install
  have so : sto o s.currentTarget = sto b s.currentTarget := h.alike.sto
  have hk : installHead (cdw s 36) (sto o s.currentTarget) = headWord s b := by
    unfold headWord
    rw [so]
  have low := sep.low
  have head := sep.head
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rowWrites] at low head
  obtain ⟨⟨k0,_⟩,⟨l0,_⟩,⟨a0,_⟩,⟨b0,_⟩,⟨c0,_⟩,⟨d0,_⟩,⟨e0,_⟩,⟨f0,_⟩⟩ := low
  have tm : cdw s 36 % 2^128 = cdw s 36 := Nat.mod_eq_of_lt ht
  -- slot 0 at `c` is `b`'s
  have c0eq : sto c s.currentTarget 0 = sto b s.currentTarget 0 := by
    rw [← so]
    exact hu.other 0 (by rw [hk]; exact fun e => k0 e.symm) (by rw [hk]; exact fun e => l0 e.symm)
  have era_c : eraWord (sto c s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [c0eq]
  -- the row words at `d` are those `_store` wrote
  have dv : ∀ i, i < 5 → sto d s.currentTarget (mapSlot (cdw s 36) 3 + i) =
      sto v s.currentTarget (mapSlot (cdw s 36) 3 + i) := by
    intro i hi
    rw [date.other _ (sep.row i hi)]
    apply root.frame
    intro _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using a0
    · exact b0
    · exact c0
    · exact d0
    · exact e0
  have w0 := dv 0 (by decide)
  simp only [Nat.add_zero] at w0
  have rowEq : loadData (sto d s.currentTarget) (mapSlot (cdw s 36) 3) =
      loadData (sto v s.currentTarget) (mapSlot (cdw s 36) 3) := by
    simp only [loadData, w0, dv 1 (by decide), dv 2 (by decide), dv 3 (by decide), dv 4 (by decide)]
  -- `_rootWritten` is set for row 0, so the computed genesis row is off
  have d0eq : sto d s.currentTarget 0 = sto w s.currentTarget 0 := date.other 0 (fun e => f0 e.symm)
  have hg : ¬ genesisFlag (sto d s.currentTarget) (cdw s 36) (eraWord (sto d s.currentTarget)) := by
    rintro ⟨z, _, bit⟩
    have t0 : cdw s 36 = 0 := by rw [tm] at z; exact z
    have s0 := root.slot0
    rw [ite_eq_left t0] at s0
    rw [d0eq, s0] at bit
    have := sto_lt v s.currentTarget 0
    omega
  -- the epoch word of the group head at `d`
  have hw1 : sto d s.currentTarget (headWord s b + 1) = sto c s.currentTarget (headWord s b + 1) := by
    obtain ⟨g0,g1,g2,g3,g4,g5⟩ := head 1 (by decide)
    rw [date.other _ g5, root.frame (fun _ => l0)]
    apply rows.other
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  have ep := hu.epoch
  rw [hk, ← hw1] at ep
  have eb := (headOf_bounds s o (cdw s 36)).2.1
  have ed : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := eff.era_eq
  have hwdef : headWord s b = headSlot (eraWord (sto b s.currentTarget)) (cdw s 36 / 2^64 % 2^64) := rfl
  have look : lookup s d 36 = liveRow s b c o := by
    unfold lookup rowView rawRow
    dsimp only
    rw [ite_eq_right hg, tm, rowEq, rows.row, ite_eq_left]
    · unfold liveRow
      rw [era_c]
    · dsimp only
      refine ⟨?_, ?_⟩
      · rw [ed, era_c, Nat.mod_eq_of_lt (eraWord_lt _)]
      · unfold storedEpoch
        rw [ed, ← hwdef, ep, Nat.mod_eq_of_lt eb]
  have stamp : (liveRow s b c o).stamp = installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36))
      (lookup s b 4).stamp (factHash 1 (lookup s b 4).id) (acceptance s) := rfl
  have c1eq : sto c s.currentTarget 1 = sto b s.currentTarget 1 := by
    rw [← so]
    obtain ⟨_, k1⟩ := sep.low (headWord s b) (by simp)
    obtain ⟨_, l1⟩ := sep.low (headWord s b + 1) (by simp)
    exact hu.other 1 (by rw [hk]; exact fun e => k1 e.symm) (by rw [hk]; exact fun e => l1 e.symm)
  refine ⟨eff, o, c, h.alike, ?_, look, ?_, ?_, ?_, c0eq, c1eq, fun x hx => (ccode x).trans (h.alike.code x hx), ccode⟩
  · rw [logs, h.logs]
  · rw [stamp]
    exact snz
  · rw [stamp]
    exact date.root
  · rw [date.root]
    exact date.nonzero

/-- An installation leaves the target live with the submitted key, its nonzero stamp, the
current era and the epoch; the group head advances and every untouched word is kept. -/
theorem edit_live (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    LiveEdit s b d ∧ (lookup s d 36).stamp ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _, _, _, _, _⟩ := dispatchFull image fresh sel run
  obtain ⟨o, r⟩ := edit_path image fresh fork sel nz run
  have l := r.live sep ht
  obtain ⟨_, _, _, _, look, nz', _⟩ := l.live
  exact ⟨l, by rw [look]; exact nz'⟩

/-- The mask fits in the final byte of a canonical edit key. -/
theorem blank_rights (size : Fits s 68) (eq : editKeyBytes s = List.replicate 192 0) :
    keyWord s 68 160 = 0 := by
  have last : (editKeyBytes s).getD 191 0 = 0 := by
    rw [eq, List.getD_replicate _ (by decide)]
  unfold editKeyBytes at last
  rw [List.getD_append_right _ (by simp only [List.length_append,be_length]; decide)] at last
  simp only [List.length_append,be_length,Nat.reduceAdd,Nat.reduceSub] at last
  rw [be_getD _ _ _ (by decide)] at last
  have small : keyWord s 68 160 < 256 := size.mask
  simpa only [Nat.reduceSub,pow_zero,Nat.div_one,Nat.mod_eq_of_lt small] using last

/-- Self-deletion is impossible when the submitted encoding is not a distinct second preimage
of the blank tuple: zero proposed rights cannot both keep the issuer's rights and need ROTATE.
So another row, holding MANAGE, authorized the removal. -/
theorem delete_authority (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0)
    (unique : Hk (editKeyBytes s) = Hk (List.replicate 192 0) → editKeyBytes s = List.replicate 192 0)
    (run : Exec 0 s b (.ok d)) :
    cdw s 4 ≠ cdw s 36 ∧ (lookup s b 4).rights &&& 1 ≠ 0 := by
  obtain ⟨o, removed⟩ := edit_delete image fresh fork sel zero run
  have manage := (edit_delete_blank image fresh fork sel zero run).2.2
  suffices other : cdw s 4 ≠ cdw s 36 from ⟨other, manage other⟩
  intro self
  have allowed := edit_permission image fresh fork sel run
  simp only [Allowed, ite_eq_left self] at allowed
  have rights := blank_rights removed.fits (unique removed.hash)
  rw [allowed.2.1] at rights
  exact allowed.1 (by rw [rights]; rfl)

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_head
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_blank
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_live
#print axioms Blanc.Lift.FlatSafeOwner.Edit.delete_authority
