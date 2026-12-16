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

/-- After an installation, the target reads back the submitted key (under slot separation). -/
theorem installed_eq (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    installed s d = rowCredential (chainOf s) (submitted s) := by
  obtain ⟨_, _, _, _, look, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  unfold installed
  rw [look]
  rfl

/-- The installed credential: the stored row is the submitted key, which is valid, whose kind is
the profile's flag at entry, which is reusable and unscoped if it manages, whose height is at most
64, and whose encoding is the six submitted words. -/
theorem edit_credential (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    installed s d = rowCredential (chainOf s) (submitted s) ∧ (installed s d).valid = true ∧
    Agile.kind (scheme (installed s d).key) = decide (oneTimeByte s b (keyWord s 68 0) ≠ 0) ∧
    ((installed s d).rights.manage = true →
      (installed s d).rights.scope = .all ∧ Agile.kind (scheme (installed s d).key) = false) ∧
    keyHeight (installed s d).key ≤ 64 ∧ keyBytes (replacement s d) = editKeyBytes s := by
  have eq := installed_eq image fresh fork sel nz sep run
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
    (sep : Separated s b) (unique : BlankUnique s) (run : Exec 0 s b (.ok d)) :
    keyBytes (replacement s d) = editKeyBytes s := by
  by_cases zero : keyWord s 68 0 = 0
  · rw [replacement, ite_eq_left zero]
    obtain ⟨_, r⟩ := edit_delete image fresh fork sel zero run
    exact (unique r.hash).symm
  exact (edit_credential image fresh fork sel zero sep run).2.2.2.2.2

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
  exact (edit_credential image fresh fork sel zero sep run).2.2.2.2.1

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.submitted_facts
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installed_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_credential
#print axioms Blanc.Lift.FlatSafeOwner.Edit.key_bytes
#print axioms Blanc.Lift.FlatSafeOwner.Edit.replacement_height
