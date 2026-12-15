import FlatV.EditModel

/-! Recover the six ABI words from the model credential. This also accounts
for fields that disappear in the model, including a reusable key's start. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

def encodeMask (r : Rights) :=
  r.manage.toNat + 2*r.rotateSelf.toNat + 4*r.issueTree.toNat +
    8*r.tx.toNat + 16*r.msg.toNat + 32*r.recover.toNat

private theorem bit (x i : Nat) : (x.testBit i).toNat = x / 2^i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^i) (by decide : 0 < 2)
  generalize x / 2^i % 2 = y at *
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> rfl

private theorem mask (x : Nat) (bound : x ≤ 32) :
    (x.testBit 0).toNat + 2*(x.testBit 1).toNat + 4*(x.testBit 2).toNat +
      8*(x.testBit 3).toNat + 16*(x.testBit 4).toNat + 32*(x.testBit 5).toNat = x := by
  simp only [bit,Nat.reducePow]
  omega

def scopeWord : Scope → Nat
  | .all => 0
  | .one a => a.safe

def keyStart : Key → Nat
  | .reusable .. => 0
  | .wots _ _ n _ => n

def keyHeight : Key → Nat
  | .reusable .. => 0
  | .wots _ _ _ n => n

def keyBytes : Option Credential → List Nat
  | none => List.replicate 192 0
  | some k =>
    be 32 (Agile.ident (scheme k.key)) ++ be 32 (keyMaterial k.key) ++
    be 32 (scopeWord k.rights.scope) ++ be 32 (keyStart k.key) ++
    be 32 (keyHeight k.key) ++ be 32 (encodeMask k.rights)

def signing (k : Credential) : SigningKey :=
  ⟨Agile.ident (scheme k.key),keyMaterial k.key,keyHeight k.key⟩

theorem installed_signing (h : Stored s d (mapSlot (cdw s 36) 3) 68) :
    signing (installed s d) = proposedKey s := by
  simp only [installed,credential,h.depth,h.id,h.material]
  split <;> simp_all only [signing,proposedKey,scheme,Agile.ident,keyMaterial,keyHeight]

def BlankUnique (s : Sevm) := Hk (editKeyBytes s) = Hk (List.replicate 192 0) →
  editKeyBytes s = List.replicate 192 0

/-- The deletion guard checks a hash. Only this normalization to the
model's blank tuple requires uniqueness at that hash. -/
theorem edit_delete_blank_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) (unique : BlankUnique s) :
    d.logs = b.logs ++ [writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 0) (toU8 (keyBytes none))] := by
  have blank := unique (edit_delete image fresh fork sel zero run).1.hash
  rw [edit_delete_logs image fresh fork sel zero run, deletedLog, blank, keyBytes]

/-- A nonzero installation uses the exact six words of the model key.
The blank-key hash assumption applies only to deletion. -/
theorem install_key_bytes (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    keyBytes (replacement s d) = editKeyBytes s := by
  rw [replacement,ite_eq_right nz]
  obtain ⟨_,_,v,_,_,post⟩ := edit_path image fresh fork sel nz run
  have h := (post.stored apart)
  have sc : scopeWord (installed s d).rights.scope = keyWord s 68 64 := by
    simp only [installed,credential,h.account]
    split <;> simp_all only [scopeWord]
  have rights : encodeMask (installed s d).rights = keyWord s 68 160 := by
    simp only [installed,credential,encodeMask,h.mask]
    exact mask _ v.rights
  have startEq : keyStart (installed s d).key = keyWord s 68 96 := by
    simp only [installed,credential,h.first,h.depth]
    split_ifs with depth
    · exact (v.kind.resolve_left (fun tree => tree.2.1.ne' depth)).2.2.1.symm
    rfl
  have key := installed_signing h
  have id := congrArg SigningKey.id key
  have material := congrArg SigningKey.material key
  have height := congrArg SigningKey.height key
  simp only [signing,proposedKey] at id material height
  simp only [keyBytes,editKeyBytes,id,material,height,startEq,rights,sc]

theorem key_bytes (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (unique : BlankUnique s) :
    keyBytes (replacement s d) = editKeyBytes s := by
  by_cases zero : keyWord s 68 0 = 0
  · rw [replacement,ite_eq_left zero]
    exact (unique (edit_delete image fresh fork sel zero run).1.hash).symm
  exact install_key_bytes image fresh fork sel apart zero run

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_blank_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.install_key_bytes
