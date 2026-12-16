import FlatV.EditUpdate
import FlatV.RetireBridge

/-! The group history codec: replay a group's writes in chronological order (`Group.writes` is
newest first) chaining `installHash`, the digest `_install` stores. An empty group's head is 0;
the genesis group's head is the head `_head` computes in era 1. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def encodeMask (r : Rights) :=
  r.manage.toNat + 2*r.rotateSelf.toNat + 4*r.issueTree.toNat +
    8*r.tx.toNat + 16*r.msg.toNat + 32*r.recover.toNat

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

def historyDigest (group epoch : Nat) : List (Nat × Option Credential) → Nat
  | [] => 0
  | (i,x) :: earlier =>
    Hk (be 32 writeTag ++
      be 32 (historyDigest group epoch earlier) ++ be 32 epoch ++ be 32 earlier.length ++
      be 32 (rowId ⟨group,i⟩) ++ keyBytes x)

def historyHead (group : Nat) (h : Local.Group) := historyDigest group h.epoch h.writes

theorem historyHead_empty (group epoch : Nat) : historyHead group ⟨epoch, []⟩ = 0 := rfl

/-- One more write is the digest `_install` stores over the group's previous head. -/
theorem historyDigest_install {group epoch i : Nat} {x : Option Credential}
    {earlier : List (Nat × Option Credential)} {fields : Nat → Nat} (bytes : keyBytes x = fieldBytes fields) :
    historyDigest group epoch ((i,x) :: earlier) =
      installHash (rowId ⟨group,i⟩) fields ⟨historyDigest group epoch earlier, epoch, earlier.length⟩ := by
  rw [historyDigest, bytes]
  rfl

/-- A group with one write: `installHash` over the empty head. -/
theorem historyHead_single {group epoch i : Nat} {x : Option Credential} {fields : Nat → Nat}
    (bytes : keyBytes x = fieldBytes fields) :
    historyHead group ⟨epoch, [(i,x)]⟩ = installHash (rowId ⟨group,i⟩) fields ⟨0, epoch, 0⟩ :=
  historyDigest_install bytes

/-- The genesis group's head is `_head`'s computed genesis head. -/
theorem historyHead_genesis (pk : Nat) : historyHead 0 (firstGroup genesisId pk) = genesisHeadOf pk := by
  simp only [historyHead, firstGroup, historyDigest, firstKey, keyBytes, genesisHeadOf, List.append_assoc,
    List.length_nil]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.historyDigest_install
#print axioms Blanc.Lift.FlatSafeOwner.Edit.historyHead_genesis
