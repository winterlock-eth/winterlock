import FlatV.ResetProof

/-! A reset sets the era, the plan hash and the successor's admission, starts the successor
group's head in the new era with one write and installs its first manager row. All separation
conditions compare storage locations modulo the EVM word size. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm}

/-- `groups[next.era][next.row >> 64]`: the successor group's head in the new era. -/
abbrev rootHead (s : Sevm) := headSlot (cdw s 36) (cdw s 68 / 2^64 % 2^64)

/-- The first write of the successor group: the root key on an empty head. -/
def firstHash (s : Sevm) : Nat := installHash (cdw s 68) (rootFields s) ⟨0,0,0⟩

/-- The registration context of that write under the new plan. -/
def firstContext (s : Sevm) : Nat := contextHash (domainWord s (planHash s)) (cdw s 68) (firstHash s) 0 1

/-- The successor's registration stamp: it binds the issuer's stamp, the context and both facts. -/
def newStamp (s : Sevm) (b : Devm) : Nat :=
  bindHash (rowView s b (cdw s 4)).stamp (firstContext s) (factHash 3 (rowView s b (cdw s 4)).id)
    (factHash 4 (cdw s 100))

/-- Reset(era, planHash), Configured(profile, true), Installed and Written. -/
def resetLogs (s : Sevm) (b : Devm) : List Log :=
  beginEvents s ++
    [installedLog s (Nat.toB256 (newStamp s b)) (Nat.toB256 (rowView s b (cdw s 4)).stamp)
      (Nat.toB256 (firstContext s)) (Nat.toB256 (factHash 3 (rowView s b (cdw s 4)).id))
      (Nat.toB256 (factHash 4 (cdw s 100))),
     writtenLog s (Nat.toB256 (cdw s 68)) (Nat.toB256 (newStamp s b)) (toU8 (fieldBytes (rootFields s)))]

/-- A state the verifier calls may leave: the entry's storage, every nonempty code kept. -/
def Observed (b o : Devm) : Prop :=
  o.getStor = b.getStor ∧ ∀ z, (b.getCode z).toList ≠ [] → o.getCode z = b.getCode z

/-- The history root `historyRoot(signer)` reads is the entry state's when the member's own
code is not empty (the genesis branch reads the member's code). -/
theorem historyOf_observed {o : Devm} {row : Nat} (obs : Observed b o)
    (code : (selfCode s b).toList ≠ []) : historyOf s o row = historyOf s b row := by
  have st : sto o s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun obs.1) _)
  have gm : genesisMaterial s o = genesisMaterial s b := by
    unfold genesisMaterial
    rw [show selfCode s o = selfCode s b from obs.2 _ code]
  unfold historyOf
  simp only [st, gm]

def BaseSlot (s : Sevm) (j : Nat) : Prop :=
  j = 0 ∨ j = 1 ∨ j = mapSlot (cdw s 100) 5

/-- The slots reset writes are pairwise apart (modulo 2^256). -/
structure Separated (s : Sevm) : Prop where
  admissionEra : 0 % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  admissionPlan : 1 % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  head : ∀ j, BaseSlot s j → ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256
  date : ∀ j, BaseSlot s j ∨ j = rootHead s ∨ j = rootHead s+1 →
    j % 2^256 ≠ mapSlot (cdw s 68) 6 % 2^256
  keyDate : ∀ i, i < 5 → (mapSlot (cdw s 68) 3+i) % 2^256 ≠ mapSlot (cdw s 68) 6 % 2^256
  row : ∀ j, BaseSlot s j ∨ j = rootHead s ∨ j = rootHead s+1 →
    ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 68) 3+i) % 2^256

/-- A slot reset does not write. -/
structure Untouched (s : Sevm) (j : Nat) : Prop where
  era : j % 2^256 ≠ 0
  plan : j % 2^256 ≠ 1
  admission : j % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256
  head : ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256
  date : j % 2^256 ≠ mapSlot (cdw s 68) 6 % 2^256
  row : ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 68) 3+i) % 2^256

/-- Storage and logs after a successful reset, in terms of the entry state. -/
structure Effect (s : Sevm) (b d : Devm) : Prop where
  era : sto d s.currentTarget 0 % 2^64 = cdw s 36
  created : createdWord (sto d s.currentTarget) = createdWord (sto b s.currentTarget)
  mark : sto d s.currentTarget 0 / 2^128 % 256 =
    if cdw s 68 = 0 then 1 else sto b s.currentTarget 0 / 2^128 % 256
  high : sto d s.currentTarget 0 / 2^136 = sto b s.currentTarget 0 / 2^136
  plan : sto d s.currentTarget 1 = planHash s
  admitted : sto d s.currentTarget (mapSlot (cdw s 100) 5) % 2^64 = cdw s 36
  retired : sto d s.currentTarget (mapSlot (cdw s 100) 5) / 2^64 =
    sto b s.currentTarget (mapSlot (cdw s 100) 5) / 2^64
  digest : sto d s.currentTarget (rootHead s) = firstHash s
  epoch : sto d s.currentTarget (rootHead s+1) % 2^64 = 0
  count : sto d s.currentTarget (rootHead s+1) / 2^64 % 2^64 = 1
  padding : sto d s.currentTarget (rootHead s+1) / 2^128 = 0
  other : ∀ j, Untouched s j → sto d s.currentTarget j = sto b s.currentTarget j
  key : loadData (sto d s.currentTarget) (mapSlot (cdw s 68) 3) =
    ⟨cdw s 100, cdw s 132, 0, 0, 0, 3, newStamp s b, cdw s 36, 0⟩
  root : ∃ o, Observed b o ∧ sto d s.currentTarget (mapSlot (cdw s 68) 6) =
    dateHash (historyOf s o (cdw s 4)) (newStamp s b) s.benvStat.time.toNat ∧
    dateHash (historyOf s o (cdw s 4)) (newStamp s b) s.benvStat.time.toNat ≠ 0
  rootNZ : sto d s.currentTarget (mapSlot (cdw s 68) 6) ≠ 0
  stamp : newStamp s b ≠ 0
  logs : d.logs = b.logs ++ resetLogs s b

theorem put64 {x v : Nat} (hv : v < 2^64) :
    put 0 64 x v % 2^64 = v ∧ put 0 64 x v / 2^64 = x / 2^64 := by
  simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero, Nat.reducePow] at hv ⊢
  omega

theorem loadData_congr {w w' : Nat → Nat} {k : Nat} (h : ∀ i, i < 5 → w (k+i) = w' (k+i)) :
    loadData w k = loadData w' k := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  unfold loadData
  rw [h0, h1, h2, h3, h4]

theorem effect (auth : Authorized s b) (applied : Applied s b d) (sep : Separated s)
    (blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0) : Effect s b d := by
  obtain ⟨o,c,u,so,co,sc,lc,cc,inst,sd,ld⟩ := applied
  obtain ⟨c1,v,w,head,_,nz,rows,mark,date,logs,_⟩ := inst
  have step := auth.guarded.step
  have ep := eraWord_pos (sto b s.currentTarget)
  have two : 2 ≤ cdw s 36 := by unfold Flat.Reconcile.Bounded.Step at step; omega
  have he := auth.era
  -- slot 0, slot 1 and the status word after `_begin`
  have z0 : (0:Nat) ≠ mapSlot (cdw s 100) 5 % 2^256 := by simpa using sep.admissionEra
  have o1 : (1:Nat) ≠ mapSlot (cdw s 100) 5 % 2^256 := by simpa using sep.admissionPlan
  have b0 : sto c s.currentTarget 0 = put 0 64 (sto b s.currentTarget 0) (cdw s 36) := by
    rw [sc]
    simp only [beginWords, beginBase, Nat.zero_mod, ite_eq_right z0, Nat.zero_ne_one, ↓reduceIte]
  have b1 : sto c s.currentTarget 1 = planHash s := by
    rw [sc]
    simp only [beginWords, beginBase, ite_eq_right sep.admissionPlan]
    rfl
  have bk : sto c s.currentTarget (mapSlot (cdw s 100) 5) =
      put 0 64 (sto b s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36) := by
    rw [sc]
    simp only [beginWords, beginBase, ↓reduceIte, ite_eq_right (Ne.symm o1), ite_eq_right (Ne.symm z0)]
  have bo (j : Nat) (z : j % 2^256 ≠ 0) (o1 : j % 2^256 ≠ 1) (k : j % 2^256 ≠ mapSlot (cdw s 100) 5 % 2^256) :
      sto c s.currentTarget j = sto b s.currentTarget j := by
    rw [sc]
    simp only [beginWords, beginBase, ite_eq_right k, ite_eq_right o1, ite_eq_right z]
  have low0 : sto c s.currentTarget 0 % 2^64 = cdw s 36 := by
    rw [b0]; exact (put64 he).1
  have ec : eraWord (sto c s.currentTarget) = cdw s 36 := by
    unfold eraWord; rw [low0, ite_eq_right (by omega)]
  -- the head `_advance` reads: the blank stored head of the new era
  have hb (i : Nat) (hi : i < 2) : sto c s.currentTarget (rootHead s+i) = 0 := by
    have a0 := sep.head 0 (.inl rfl) i hi
    have a1 := sep.head 1 (.inr (.inl rfl)) i hi
    have a2 := sep.head _ (.inr (.inr rfl)) i hi
    rw [bo _ (fun h => a0 (by rw [h]; rfl)) (fun h => a1 (by rw [h]; rfl)) (fun h => a2 h.symm), blank i hi]
  have hh : headOf s c (cdw s 68) = ⟨0,0,0⟩ := by
    unfold headOf headWords
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    simp only [Nat.add_zero] at h0
    simp only [ec, h0, h1, Nat.zero_div, Nat.zero_mod]
    rw [ite_eq_right (by omega)]
  have loc : installHead (cdw s 68) (sto c s.currentTarget) = rootHead s := by
    unfold installHead; rw [ec]
  rw [hh] at head nz rows date logs
  obtain ⟨hdig,hep,hcnt,hpad,hoth⟩ := head
  rw [loc] at hdig hep hcnt hpad hoth
  -- the state after the two head words
  have h0c (j : Nat) (away : ∀ i, i < 2 → j % 2^256 ≠ (rootHead s+i) % 2^256) :
      sto c1 s.currentTarget j = sto c s.currentTarget j :=
    hoth j (by simpa using away 0 (by decide)) (away 1 (by decide))
  have c10 : sto c1 s.currentTarget 0 = sto c s.currentTarget 0 :=
    h0c 0 (fun i hi => sep.head 0 (.inl rfl) i hi)
  have c11 : sto c1 s.currentTarget 1 = sto c s.currentTarget 1 :=
    h0c 1 (fun i hi => sep.head 1 (.inr (.inl rfl)) i hi)
  have ec1 : eraWord (sto c1 s.currentTarget) = cdw s 36 := by
    unfold eraWord; rw [c10, low0, ite_eq_right (by omega)]
  have pw : planWord s c1 % 2^256 = planHash s := by
    unfold planWord
    rw [c10, low0, ite_eq_right (by omega), c11, b1]
    exact Nat.mod_eq_of_lt (by unfold planHash; exact Hk_lt _)
  have stampEq : installStamp s c1 (cdw s 68) (rootFields s) ⟨0,0,0⟩
      (rowView s b (cdw s 4)).stamp (factHash 3 (rowView s b (cdw s 4)).id) (factHash 4 (cdw s 100)) =
      newStamp s b := by
    unfold installStamp installContext newStamp firstContext firstHash
    rw [pw]
  have ctxEq : installContext s c1 (cdw s 68) (rootFields s) ⟨0,0,0⟩ = firstContext s := by
    unfold installContext firstContext firstHash
    rw [pw]
  rw [stampEq, ec1] at rows
  rw [stampEq] at date nz
  unfold installLogs at logs
  rw [stampEq, ctxEq] at logs
  obtain ⟨rrow,roth⟩ := rows
  obtain ⟨m0,moth⟩ := mark
  obtain ⟨droot,dnz,doth⟩ := date
  have su : sto d s.currentTarget = sto u s.currentTarget := by rw [sto_state sd]
  have z1 : (1:Nat) % 2^256 ≠ 0 := by decide
  -- slot 0
  have s0 : sto d s.currentTarget 0 = if cdw s 68 = 0 then
      2^136 * (put 0 64 (sto b s.currentTarget 0) (cdw s 36) / 2^136) +
        (2^128 * 1 + put 0 64 (sto b s.currentTarget 0) (cdw s 36) % 2^128)
      else put 0 64 (sto b s.currentTarget 0) (cdw s 36) := by
    rw [su, doth 0 (sep.date 0 (.inl (.inl rfl))), m0, roth 0 (sep.row 0 (.inl (.inl rfl))), c10, b0]
  have x0 := sto_lt b s.currentTarget 0
  -- slots 1 and the status word
  have s1 : sto d s.currentTarget 1 = planHash s := by
    rw [su, doth 1 (sep.date 1 (.inl (.inr (.inl rfl)))), moth 1 z1, roth 1 (sep.row 1 (.inl (.inr (.inl rfl)))),
      c11, b1]
  have sk : sto d s.currentTarget (mapSlot (cdw s 100) 5) =
      put 0 64 (sto b s.currentTarget (mapSlot (cdw s 100) 5)) (cdw s 36) := by
    rw [su, doth _ (sep.date _ (.inl (.inr (.inr rfl)))), moth _ (fun h => z0 (by rw [← h])),
      roth _ (sep.row _ (.inl (.inr (.inr rfl)))), h0c _ (sep.head _ (.inr (.inr rfl))), bk]
  -- the head words
  have hz (i : Nat) (hi : i < 2) : (rootHead s + i) % 2^256 ≠ 0 := by
    have := sep.head 0 (.inl rfl) i hi
    simp only [Nat.zero_mod] at this
    exact fun h => this h.symm
  have sh (i : Nat) (hi : i < 2) : sto d s.currentTarget (rootHead s + i) = sto c1 s.currentTarget (rootHead s + i) := by
    have hd := sep.date (rootHead s + i) (.inr (by rcases (show i = 0 ∨ i = 1 by omega) with h | h <;> subst h <;> simp))
    have hr := sep.row (rootHead s + i) (.inr (by rcases (show i = 0 ∨ i = 1 by omega) with h | h <;> subst h <;> simp))
    rw [su, doth _ hd, moth _ (hz i hi), roth _ hr]
  have sh0 := sh 0 (by decide)
  have sh1 := sh 1 (by decide)
  simp only [Nat.add_zero] at sh0
  have hb1 := hb 1 (by decide)
  refine ⟨?_,?_,?_,?_,s1,?_,?_,?_,?_,?_,?_,?_,?_,⟨o,⟨so,co⟩,by rw [su]; exact droot,dnz⟩,by rw [su, droot]; exact dnz,nz,?_⟩
  · rw [s0]; split <;> simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero,
      Nat.reducePow] at x0 he ⊢ <;> omega
  · unfold createdWord
    rw [s0]; split <;> simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero,
      Nat.reducePow] at x0 he ⊢ <;> omega
  · rw [s0]; split <;> simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero,
      Nat.reducePow] at x0 he ⊢ <;> omega
  · rw [s0]; split <;> simp only [put, Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.mod_one, Nat.add_zero,
      Nat.reducePow] at x0 he ⊢ <;> omega
  · rw [sk]; exact (put64 he).1
  · rw [sk]; exact (put64 he).2
  · rw [sh0, hdig]; rfl
  · rw [sh1, hep]
  · rw [sh1, hcnt]
  · rw [sh1, hpad, hb1, Nat.zero_div]
  · intro j away
    rw [su, doth j away.date, moth j away.era, roth j away.row, h0c j away.head,
      bo j away.era away.plan away.admission]
  · rw [loadData_congr (w' := sto v s.currentTarget) ?_, rrow]
    · simp [rootFields]
    intro i hi
    have hz' : (mapSlot (cdw s 68) 3 + i) % 2^256 ≠ 0 := by
      have := sep.row 0 (.inl (.inl rfl)) i hi
      simp only [Nat.zero_mod] at this
      exact fun h => this h.symm
    rw [su, doth _ (sep.keyDate i hi), moth _ hz']
  · rw [ld, logs, lc]
    simp only [resetLogs, List.append_assoc]

end Blanc.Lift.FlatSafeOwner.Reset
