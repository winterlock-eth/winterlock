import FlatV.EditModel

/-! The installed key in model terms: `_valid`'s checks read on the six submitted words, which
the target row holds after an installation (under slot separation). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d x : Devm}

private theorem bit (x i : Nat) : (x.testBit i).toNat = x / 2^i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^i) (by decide : 0 < 2)
  generalize x / 2^i % 2 = y at *
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> rfl

private theorem mask (x : Nat) (bound : x ≤ 32) :
    (x.testBit 0).toNat + 2*(x.testBit 1).toNat + 4*(x.testBit 2).toNat +
      8*(x.testBit 3).toNat + 16*(x.testBit 4).toNat + 32*(x.testBit 5).toNat = x := by
  simp only [bit, Nat.reducePow]
  omega

/-- The deletion guard compares hashes only. Reading the submitted words as the blank key
needs this one hash to have no second preimage. -/
def BlankUnique (s : Sevm) := Hk (editKeyBytes s) = Hk (List.replicate 192 0) →
  editKeyBytes s = List.replicate 192 0

/-- What `_valid` establishes about the submitted key, read as a model credential: it is valid,
its kind is the profile's flag, a manager is reusable and unscoped, its height is at most 64,
and its encoding is the six submitted words. -/
theorem submitted_facts (chain : Nat) (v : ValidEnrollment s x 68) :
    let k := rowCredential chain (submitted s)
    k.valid = true ∧ Agile.kind (scheme k.key) = decide (oneTimeByte s x (keyWord s 68 0) ≠ 0) ∧
    (k.rights.manage = true → k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false) ∧
    keyHeight k.key ≤ 64 ∧ keyBytes (some k) = editKeyBytes s := by
  intro k
  have hk : k = rowCredential chain (submitted s) := rfl
  rcases v.kind with ⟨byte, pos, le, tx, specific, _⟩ | ⟨byte, zero, start, _⟩
  · have hne : keyWord s 68 128 ≠ 0 := pos.ne'
    have kv : k = ⟨.wots (keyWord s 68 0) (keyWord s 68 32) (keyWord s 68 96) (keyWord s 68 128),
        payment ⟨chain, keyWord s 68 64⟩⟩ := by
      simp only [hk, rowCredential, submitted, ite_eq_right hne, tx, ite_eq_right specific.ne']
      rfl
    rw [kv]
    refine ⟨?_, ?_, ?_, le, ?_⟩
    · simp [Credential.valid, Credential.treeFor, pos, payment]
    · simp [scheme, Agile.kind, byte]
    · intro bad
      simp [payment] at bad
    · simp only [keyBytes, editKeyBytes, scheme, Agile.ident, keyMaterial, scopeWord, keyStart, keyHeight, payment,
        tx]
      rfl
  · have kv : k = ⟨.reusable (keyWord s 68 0) (keyWord s 68 32),
        { manage := (keyWord s 68 160).testBit 0, rotateSelf := (keyWord s 68 160).testBit 1,
          issueTree := (keyWord s 68 160).testBit 2, tx := (keyWord s 68 160).testBit 3,
          msg := (keyWord s 68 160).testBit 4, recover := (keyWord s 68 160).testBit 5,
          scope := if keyWord s 68 64 = 0 then .all else .one ⟨chain, keyWord s 68 64⟩ }⟩ := by
      simp only [hk, rowCredential, submitted, zero, ↓reduceIte]
    rw [kv]
    refine ⟨?_, by simp [scheme, Agile.kind, byte], ?_, by simp [keyHeight], ?_⟩
    · by_cases recover : (keyWord s 68 160).testBit 5 = true
      · have eq : keyWord s 68 160 = 32 := by
          have := v.rights
          simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.reducePow, decide_eq_true_eq] at recover
          omega
        obtain ⟨_, _, _, unscoped⟩ := v.privileged (by rw [eq]; decide)
        simp only [eq, unscoped, ↓reduceIte, Credential.valid]
        decide
      simp [Credential.valid, recover]
    · intro manage
      have low : keyWord s 68 160 &&& 1 ≠ 0 := by
        rw [and_1]
        simp only [Nat.testBit_zero, decide_eq_true_eq] at manage
        omega
      rw [(v.manager low).2, ite_eq_left rfl]
      exact ⟨rfl, rfl⟩
    · have sc : scopeWord (if keyWord s 68 64 = 0 then Scope.all else .one ⟨chain, keyWord s 68 64⟩) =
          keyWord s 68 64 := by
        split
        · rename_i h
          exact h.symm
        · rfl
      simp only [keyBytes, editKeyBytes, scheme, Agile.ident, keyMaterial, keyStart, keyHeight, encodeMask, sc,
        mask _ v.rights, start, zero]

/-- Local slot exclusions for the target row alone: its five words miss the dated slot
(`dated[target]`, mapping 6) and slot 0 (`_rootWritten`). -/
structure Apart (s : Sevm) : Prop where
  date : ∀ i, i < 5 → (mapSlot (cdw s 36) 3 + i) % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256
  zero : ∀ i, i < 5 → (mapSlot (cdw s 36) 3 + i) % 2^256 ≠ 0

theorem Separated.apart (sep : Separated s b) : Apart s := by
  refine ⟨sep.row, fun i hi => ?_⟩
  have low := sep.low
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rowWrites] at low
  obtain ⟨_, _, ⟨a0, _⟩, ⟨b0, _⟩, ⟨c0, _⟩, ⟨d0, _⟩, ⟨e0, _⟩, _⟩ := low
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
  · simpa using a0
  · exact b0
  · exact c0
  · exact d0
  · exact e0

private theorem loadData_keep {w w' : Nat → Nat} {k : Nat} (h : ∀ i, i < 5 → w (k+i) = w' (k+i)) :
    loadData w k = loadData w' k := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  simp only [Nat.add_zero] at h0
  unfold loadData
  rw [h0, h1, h2, h3, h4]

/-- After an installation the target's stored row is the submitted key with the stamp `_install`
computed, the era at the advanced state `c` and the head's epoch. `_install` starts at `o` (the
entry's storage and nonempty code); `_advance` takes `o`'s target head to `c`, which keeps `o`'s code.
Only the target row's own slot exclusions are needed (`Apart`). -/
theorem stored_row (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (apart : Apart s) (run : Exec 0 s b (.ok d)) :
    ∃ o c, Alike o b ∧ Advanced s o (sto c s.currentTarget) ∧ (∀ x, c.getCode x = o.getCode x) ∧
      installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
        (factHash 1 (lookup s b 4).id) (acceptance s) ≠ 0 ∧
      storedRow s d = ⟨keyWord s 68 0, keyWord s 68 32, keyWord s 68 64, keyWord s 68 96, keyWord s 68 128,
        keyWord s 68 160, installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
          (factHash 1 (lookup s b 4).id) (acceptance s), eraWord (sto c s.currentTarget),
        (headOf s o (cdw s 36)).epoch⟩ := by
  obtain ⟨o, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨c, v, w, hu, _, nzs, rows, root, date, _, _, ccode⟩ := r.install
  refine ⟨o, c, r.alike, hu, ccode, nzs, ?_⟩
  have keep : ∀ i, i < 5 → sto d s.currentTarget (mapSlot (cdw s 36) 3 + i) =
      sto v s.currentTarget (mapSlot (cdw s 36) 3 + i) := by
    intro i hi
    rw [date.other _ (apart.date i hi), root.other _ (apart.zero i hi)]
  unfold storedRow
  rw [loadData_keep keep]
  exact rows.row

/-- After an installation, the target's stored row holds the submitted key (`Apart` only). -/
theorem installed_submitted (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (apart : Apart s) (run : Exec 0 s b (.ok d)) :
    installed s d = rowCredential (chainOf s) (submitted s) := by
  obtain ⟨_, _, _, _, _, _, row⟩ := stored_row image fresh fork sel nz apart run
  unfold installed
  rw [row]
  rfl

/-- After an installation, the target reads back the submitted key (under slot separation). -/
theorem installed_eq (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    installed s d = rowCredential (chainOf s) (submitted s) :=
  installed_submitted image fresh fork sel nz sep.apart run

/-- Under slot separation `rowAt(target)` after an installation decodes to the stored row's
credential. -/
theorem installed_live (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    rowCredential (chainOf s) (lookup s d 36) = installed s d := by
  obtain ⟨_, _, _, _, look, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  rw [installed_eq image fresh fork sel nz sep run, look]
  rfl

/-- The installed credential: the stored row is the submitted key, which is valid, whose kind is
the profile's flag at entry, which is reusable and unscoped if it manages, whose height is at most
64, and whose encoding is the six submitted words. -/
theorem edit_credential (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (apart : Apart s) (run : Exec 0 s b (.ok d)) :
    installed s d = rowCredential (chainOf s) (submitted s) ∧ (installed s d).valid = true ∧
    Agile.kind (scheme (installed s d).key) = decide (oneTimeByte s b (keyWord s 68 0) ≠ 0) ∧
    ((installed s d).rights.manage = true →
      (installed s d).rights.scope = .all ∧ Agile.kind (scheme (installed s d).key) = false) ∧
    keyHeight (installed s d).key ≤ 64 ∧ keyBytes (replacement s d) = editKeyBytes s := by
  have eq := installed_submitted image fresh fork sel nz apart run
  obtain ⟨_, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨x, alike, valid⟩ := r.valid
  have byte : oneTimeByte s x (keyWord s 68 0) = oneTimeByte s b (keyWord s 68 0) := by
    unfold oneTimeByte
    rw [alike.sto]
  obtain ⟨v, kind, manage, height, bytes⟩ := submitted_facts (chainOf s) valid
  rw [byte] at kind
  rw [eq]
  refine ⟨rfl, v, kind, manage, height, ?_⟩
  rw [replacement, ite_eq_right nz, eq]
  exact bytes

/-- The model's new value of the target is encoded by the six submitted words: an installation's
key (under slot separation), or the blank key of a deletion (given `BlankUnique`). -/
theorem key_bytes (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (apart : Apart s) (unique : BlankUnique s) (run : Exec 0 s b (.ok d)) :
    keyBytes (replacement s d) = editKeyBytes s := by
  by_cases zero : keyWord s 68 0 = 0
  · rw [replacement, ite_eq_left zero]
    obtain ⟨_, r⟩ := edit_delete image fresh fork sel zero run
    exact (unique r.hash).symm
  exact (edit_credential image fresh fork sel zero apart run).2.2.2.2.2

/-- A nonzero installation uses the exact six words of the model key. The blank-key hash
assumption applies only to deletion. -/
theorem install_key_bytes (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    keyBytes (replacement s d) = editKeyBytes s :=
  (edit_credential image fresh fork sel nz apart run).2.2.2.2.2

/-- The deletion guard checks a hash. Only this normalization of the `Written` payload to the
model's blank tuple requires uniqueness at that hash. -/
theorem edit_delete_blank_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) (unique : BlankUnique s) :
    d.logs = b.logs ++ [writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 0) (toU8 (keyBytes none))] := by
  obtain ⟨_, r⟩ := edit_delete image fresh fork sel zero run
  rw [edit_delete_logs image fresh fork sel zero run, deletedLog, unique r.hash, keyBytes]

/-- Every key an edit installs has height at most 64 (`_valid`: a one-time key 1 to 64, a
reusable key 0). -/
theorem replacement_height {k : Credential} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (run : Exec 0 s b (.ok d)) (some : replacement s d = some k) :
    keyHeight k.key ≤ 64 := by
  by_cases zero : keyWord s 68 0 = 0
  · rw [replacement, ite_eq_left zero] at some
    cases some
  rw [replacement, ite_eq_right zero, Option.some.injEq] at some
  rw [← some]
  exact (edit_credential image fresh fork sel zero sep.apart run).2.2.2.2.1

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.submitted_facts
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Separated.apart
#print axioms Blanc.Lift.FlatSafeOwner.Edit.stored_row
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installed_submitted
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installed_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installed_live
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_credential
#print axioms Blanc.Lift.FlatSafeOwner.Edit.key_bytes
#print axioms Blanc.Lift.FlatSafeOwner.Edit.install_key_bytes
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_blank_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.replacement_height
