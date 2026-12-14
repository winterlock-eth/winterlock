import Flat.Reconcile.Loss
import Flat.Local.Networks

/-! Symbolic signatures keyed by exact statements. Ordinary edits are
limited to the two initial rotations and one subsequent device registration.
Each recovery test lists the specific authenticated releases and acceptances
available to the submitter. No cryptographic bytes are constructed. -/
namespace Flat.Reconcile.Examples

def origin : Plan := ⟨0, 0, 7, 1, 100⟩
def successor : Plan := ⟨1, 0, 7, 2, 400⟩
def different : Plan := ⟨1, 0, 7, 2, 500⟩

def manager (pk : Nat) : Credential :=
  ⟨.reusable 1 pk, {manage := true, rotateSelf := true}⟩

def rotate (pk : Nat) : Local.Packet :=
  ⟨⟨0, 7, (clean origin).book 0, 0,
    .set ((clean origin).book 0) 7 (some (manager pk))⟩, [], []⟩

def device := Local.Networks.laptop 900
def add : Local.Packet :=
  ⟨⟨0, 7, (clean successor).book 0, 1, .set ⟨0, []⟩ 1 (some device)⟩, [], []⟩

def edits : List (Plan × Key × Key × Local.Request) :=
  [(origin, origin.key, (manager 200).key, (rotate 200).req),
   (origin, origin.key, (manager 300).key, (rotate 300).req),
   (successor, successor.key, device.key, add.req)]

def ordinary (era : Plan) : Local.Rules :=
  { authorize := fun key owner r _ =>
      owner == 99 && edits.any fun (e, k, _, op) => (era, key, r) == (e, k, op)
    possess := fun key owner r _ =>
      owner == 99 && edits.any fun (e, _, k, op) => (era, key, r) == (e, k, op)
    approvals := fun _ _ => Flat.Example.w }

abbrev Evidence := List (Key × Role × Consent)

def rules (proofs : Evidence) : Rules :=
  ⟨fun key role c => proofs.contains (key, role, c), ordinary⟩

def branch (pk : Nat) := edit (rules []) 99 (clean origin) origin (rotate pk)
def consent (chain pk : Nat) (dest : Plan) : Consent :=
  ⟨99, chain, origin, 0, 7,
    ((clean origin).book 0).put 7 (some (manager pk)), dest⟩

def left := consent 1 200 successor
def right := consent 2 300 successor
def pair (actor : Key) (c : Consent) : Evidence :=
  [(actor, .release, c), (c.next.key, .accept, c)]

def fromB := pair (manager 200).key left
def fromC := pair (manager 300).key right

def deliver (proofs : Evidence) (chain : Nat) (s : Option State) (c : Consent) :=
  s.bind fun x => reset (rules proofs) 99 chain x c

def joinedB := deliver fromB 1 (branch 200) left
def joinedC := deliver fromC 2 (branch 300) right

def keyAt (s : Option State) (group id : Nat) :=
  s.bind fun x => ((x.book group).get id).map fun row => row.1.key

def continueWith (s : Option State) :=
  s.bind fun x => edit (rules []) 99 x successor add

/-- B and C really are different registrations reached by independent
rotations from A. The successor D can authorize the same device on each. -/
theorem working_reconciliation :
    keyAt (branch 200) 0 7 = some (manager 200).key ∧
    keyAt (branch 300) 0 7 = some (manager 300).key ∧
    keyAt joinedB 0 7 = some successor.key ∧ keyAt joinedC 0 7 = some successor.key ∧
    keyAt (continueWith joinedB) 1 1 = some device.key ∧
    keyAt (continueWith joinedC) 1 1 = some device.key := by decide

/-- C's release is missing. Even if D has accepted, B's release cannot
substitute for C's. Explicitly test the chain check with the same manager. -/
theorem lost_C :
    joinedB.isSome = true ∧
    (deliver (fromB ++ [(successor.key, .accept, right)]) 2 (branch 300) right).isNone = true ∧
    (deliver (pair (manager 200).key right) 2 (branch 300) right).isNone = true ∧
    (deliver fromB 2 (branch 200) left).isNone = true ∧
    (deliver [((manager 200).key, .release, left)] 1 (branch 200) left).isNone = true := by decide

/-- The signer identity remains authorized through a copied private key.
Two successors at height 1 have unequal signature domains. The first reset
accepted at a branch rules out the other consent for that same prior era. -/
def competing := consent 2 300 different
def fromCopy := pair (manager 300).key competing
def rival := deliver fromCopy 2 (branch 300) competing

theorem copied_C :
    keyAt joinedC 0 7 = some successor.key ∧ keyAt rival 0 7 = some different.key ∧
    successor.height = different.height ∧ successor ≠ different ∧
    (deliver fromC 2 rival right).isNone = true ∧
    (deliver fromCopy 2 joinedC competing).isNone = true ∧
    (continueWith rival).isNone = true := by decide

/-- If C is compromised, the competing successor can win locally. The
release is explicitly scoped to chain 2. B still installs D on chain 1. -/
theorem compromised_C :
    (deliver fromCopy 1 (branch 200) competing).isNone = true ∧
    keyAt joinedB 0 7 = some successor.key ∧
    keyAt rival 0 7 = some different.key ∧
    (deliver fromC 2 rival right).isNone = true := by decide

/-- Recovery is repeatable even when the branches have different reset
heights, conditional on both remaining managers cooperating. -/
def finalPlan : Plan := ⟨2, 3, 5, 2, 600⟩
def againB : Consent := ⟨99, 1, successor, 0, 7, (clean successor).book 0, finalPlan⟩
def againC := consent 2 300 finalPlan
def finalB := deliver (pair successor.key againB) 1 (continueWith joinedB) againB
def finalC := deliver (pair (manager 300).key againC) 2 (branch 300) againC

theorem different_heights :
    keyAt finalB 3 5 = some finalPlan.key ∧ keyAt finalC 3 5 = some finalPlan.key ∧
    keyAt finalB 1 1 = none ∧ keyAt finalB 0 7 = none ∧
    (deliver fromB 1 finalB left).isNone = true ∧
    (continueWith finalB).isNone = true := by decide

end Flat.Reconcile.Examples
