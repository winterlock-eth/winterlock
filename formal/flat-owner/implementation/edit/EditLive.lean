import FlatV.EditResult

/-! Final storage after both the group update and the key assignment. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

variable {s : Sevm} {b d : Devm}

def OutsideRow (s : Sevm) (j : Nat) : Prop :=
  (∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256) ∧
  j % 2^256 ≠ mapSlot (cdw s 36) 7 % 2^256

/-- A word missed by both stages of an edit. -/
def Untouched (s : Sevm) (b : Devm) (j : Nat) : Prop :=
  let k := editHeadSlot s (sto b s.currentTarget)
  j % 2^256 ≠ k % 2^256 ∧ j % 2^256 ≠ (k+1) % 2^256 ∧ OutsideRow s j

/-- Only the concrete storage slots used by this edit must be separated. -/
structure Separated (s : Sevm) (b : Devm) : Prop where
  apart : Apart s
  era : Untouched s b 0
  plan : Untouched s b 1
  digest : OutsideRow s (editHeadSlot s (sto b s.currentTarget))
  counters : OutsideRow s (editHeadSlot s (sto b s.currentTarget) + 1)

def expectedRow (s : Sevm) (w : Nat → Nat) : RowData :=
  ⟨keyWord s 68 0, keyWord s 68 32, keyWord s 68 64, keyWord s 68 96,
    keyWord s 68 128, keyWord s 68 160, registration s w (w 1), w 0 % 2^64, oldEpoch s w⟩

/-- The final frame excludes the row as well as the group head. The
intermediate `Advanced.other` frame only excludes the head. -/
structure HeadEffect (s : Sevm) (b d : Devm) : Prop where
  era : sto d s.currentTarget 0 = sto b s.currentTarget 0
  plan : sto d s.currentTarget 1 = sto b s.currentTarget 1
  digest : let w := sto b s.currentTarget
           sto d s.currentTarget (editHeadSlot s w) = writeHash s w
  epoch : let w := sto b s.currentTarget
          sto d s.currentTarget (editHeadSlot s w + 1) % 2^64 = oldEpoch s w
  count : let w := sto b s.currentTarget
          sto d s.currentTarget (editHeadSlot s w + 1) / 2^64 % 2^64 = newCount s w
  frame : ∀ j, Untouched s b j → sto d s.currentTarget j = sto b s.currentTarget j

structure LiveEdit (s : Sevm) (b d : Devm) : Prop extends HeadEffect s b d where
  live : lookupData (sto d s.currentTarget) (cdw s 36) = expectedRow s (sto b s.currentTarget)
  history : let w := sto b s.currentTarget
            sto d s.currentTarget (mapSlot (cdw s 36) 7) =
              dateHash (predecessor s w) (registration s w (w 1)) s.benvStat.number
  dated : sto d s.currentTarget (mapSlot (cdw s 36) 7) ≠ 0
  authority : factHash 1 (issuerKey s b).id ≠ 0
  possession : acceptance s = 0 ↔ keyWord s 68 128 ≠ 0
  stamp : registration s (sto b s.currentTarget) (sto b s.currentTarget 1) ≠ 0

theorem LiveEdit.nonzero (h : LiveEdit s b d) :
    (lookupData (sto d s.currentTarget) (cdw s 36)).stamp ≠ 0 := by
  rw [h.live]
  exact h.stamp

theorem WrittenFields.readBack {fields : Nat → Nat} {k stamp epoch : Nat}
    (h : WrittenFields s b d k fields stamp epoch) :
    rowData (sto d s.currentTarget) k =
      ⟨fields 0, fields 32, fields 64, fields 96,
        fields 128, fields 160, stamp, sto b s.currentTarget 0 % 2^64, epoch⟩ := by
  obtain ⟨⟨id,material,scope,start,height,rights⟩,tag,era,ep,_⟩ := h
  change sto d s.currentTarget k / 1 % 2^256 = _ at id
  change sto d s.currentTarget (k+1) / 1 % 2^256 = _ at material
  change sto d s.currentTarget (k+3) / 1 % 2^256 = _ at tag
  simp only [Nat.div_one,Nat.mod_eq_of_lt (sto_lt ..)] at id material tag
  change sto d s.currentTarget (k+2) / 1 % 2^160 = _ at scope
  change sto d s.currentTarget (k+4) / 1 % 2^64 = _ at era
  simp only [Nat.div_one] at scope era
  simp only [rowData,RowData.mk.injEq]
  exact ⟨id,material,scope,start,height,rights,tag,era,ep⟩

theorem DatedFields.readBack {fields : Nat → Nat} {target stamp epoch oldRoot : Nat}
    (h : DatedFields s b d target fields stamp epoch oldRoot)
    (sep : ∀ i, i < 5 → (mapSlot target 3 + i)%2^256 ≠ mapSlot target 7 % 2^256) :
    rowData (sto d s.currentTarget) (mapSlot target 3) =
      ⟨fields 0, fields 32, fields 64, fields 96,
        fields 128, fields 160, stamp, sto b s.currentTarget 0 % 2^64, epoch⟩ := by
  obtain ⟨e, w, a⟩ := h
  rw [← w.readBack]
  have zero := a.other _ (sep 0 (by decide))
  simp only [Nat.add_zero] at zero
  simp only [rowData,zero,a.other _ (sep 1 (by decide)),a.other _ (sep 2 (by decide)),
    a.other _ (sep 3 (by decide)),a.other _ (sep 4 (by decide))]

theorem headEffect {c : Devm} (advance : Advanced s (sto b s.currentTarget) (sto c s.currentTarget))
    (other : ∀ j, OutsideRow s j → sto d s.currentTarget j = sto c s.currentTarget j)
    (sep : Separated s b) : HeadEffect s b d := by
  have before : ∀ j, Untouched s b j → sto c s.currentTarget j = sto b s.currentTarget j :=
    fun j u => advance.other j u.1 u.2.1
  have frame : ∀ j, Untouched s b j → sto d s.currentTarget j = sto b s.currentTarget j :=
    fun j u => (other j u.2.2).trans (before j u)
  have counters := other _ sep.counters
  refine ⟨frame 0 sep.era,frame 1 sep.plan,?_,?_,?_,frame⟩
  · exact (other _ sep.digest).trans advance.digest
  · dsimp only
    rw [counters]
    exact advance.epoch
  · dsimp only
    rw [counters]
    exact advance.count

theorem Applied.live (h : Applied s b d) (sep : Separated s b) : LiveEdit s b d := by
  obtain ⟨authority,extra,c,advance,stamp,write⟩ := h
  have before : ∀ j, Untouched s b j → sto c s.currentTarget j = sto b s.currentTarget j :=
    fun j u => advance.other j u.1 u.2.1
  have effect := headEffect advance (fun j u => write.other j u.1 u.2) sep
  have read := write.readBack sep.apart
  rw [before 1 sep.plan] at stamp read
  rw [before 0 sep.era] at read
  have counters := write.other _ sep.counters.1 sep.counters.2
  have epoch : rowHead (sto d s.currentTarget) (cdw s 36) = oldEpoch s (sto b s.currentTarget) := by
    unfold rowHead
    rw [effect.era]
    unfold editHeadSlot at counters
    rw [counters]
    exact advance.epoch
  have acc : acceptance s = 0 ↔ keyWord s 68 128 ≠ 0 := by
    unfold acceptance
    split_ifs with h
    · exact iff_of_false (extra h) (fun ne => ne h)
    · exact iff_of_true rfl h
  obtain ⟨_,_,date⟩ := write
  have root := date.root
  have nz := date.nonzero
  rw [before 1 sep.plan] at root nz
  refine ⟨effect,?_,root,by rw [root]; exact nz,authority,acc,stamp⟩
  unfold lookupData expectedRow
  simp only [read,epoch,effect.era,↓reduceIte]

/-- A sibling may read the same epoch word, since the edit changes
the write count but preserves the low 64 bits. -/
structure Unrelated (s : Sevm) (b : Devm) (z : Nat) : Prop where
  row : ∀ i, i < 5 → Untouched s b (mapSlot z 3 + i)
  epoch : z / 2^64 ≠ cdw s 36 / 2^64 →
    Untouched s b (headSlot (sto b s.currentTarget 0 % 2^64) (z / 2^64) + 1)

theorem HeadEffect.other (live : HeadEffect s b d) {z : Nat}
    (away : Unrelated s b z) :
    lookupData (sto d s.currentTarget) z = lookupData (sto b s.currentTarget) z := by
  have epoch : rowHead (sto d s.currentTarget) z = rowHead (sto b s.currentTarget) z := by
    unfold rowHead
    rw [live.era]
    by_cases same : z / 2^64 = cdw s 36 / 2^64
    · rw [same]
      exact live.epoch
    rw [live.frame _ (away.epoch same)]
  have row : rowData (sto d s.currentTarget) (mapSlot z 3) =
      rowData (sto b s.currentTarget) (mapSlot z 3) := by
    unfold rowData
    rw [live.frame (mapSlot z 3) (away.row 0 (by decide)),live.frame _ (away.row 1 (by decide)),
      live.frame _ (away.row 2 (by decide)),live.frame _ (away.row 3 (by decide)),
      live.frame _ (away.row 4 (by decide))]
  simp only [lookupData,row,live.era,epoch]

end Blanc.Lift.FlatSafeOwner.Edit
