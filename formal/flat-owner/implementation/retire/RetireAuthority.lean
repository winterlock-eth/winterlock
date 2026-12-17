import FlatV.RetireModel
import FlatV.RetireManager

/-! Interpretation of the manager reads. The query about the survivor is
answered from the final storage image. No assumption about its group. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

theorem rowId_lt (r : Agile.Row) (lo : r.id < 2^64) (hi : r.group < 2^64) : rowId r < 2^128 :=
  (rowId_split r lo hi).2.2

/-- Name the row and profile observations made by an individual call: the state it read,
the row `rowAt` returned there, its manage bit, its profile's gate and observation.
Memory laws below are local to these witnesses. -/
structure Inspection (s : Sevm) (b : Devm) (r : Agile.Row) where
  state : Devm
  same : state.state = b.state
  bit : (rowView s state (rowId r)).rights % 2 = 1
  gate : Gate s state (rowView s state (rowId r)).id
  observed : Observed s state (rowView s state (rowId r)).id

theorem inspect (bound : rowId r < 2^256) (h : Manager s b (Nat.toB256 (rowId r))) :
    Nonempty (Inspection s b r) := by
  obtain ⟨bit,gate,obs⟩ := h
  rw [toNat_toB256', Nat.mod_eq_of_lt bound] at bit gate obs
  exact ⟨b,rfl,bit,gate,obs⟩

/-- Remaining profile obligations for a row lookup. A deleted row has zero rights.
The observer relates a successful profile check to the pinned descriptor, code
and dependencies. -/
structure ReadLaw (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop where
  hash : c.slot = mapSlot
  row : let x := rowView s i.state (rowId r)
        match live c (words s b) r with
        | none => x.rights % 2 = 0
        | some (k,_) => (x.rights % 2 = 1 ↔ k.rights.manage = true) ∧ x.id = Agile.ident (scheme k.key)
  observe : ∀ v, (rowView s i.state (rowId r)).id = Agile.ident v → Observed s i.state (Agile.ident v) →
    (profileOf c (words s b) (Agile.ident v)).oneTime = Agile.kind v →
    Agile.present e v = true

/-- This follows from validation at enrollment in the intended system.
The compiled manager helper itself only tests bit zero. -/
def Canonical (m : Agile.State) (r : Agile.Row) : Prop :=
  ∀ k g, Agile.row m r = some (k,g) → k.rights.manage = true →
    k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false

structure ManagerFacts (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env)
    (r : Agile.Row) (k : Credential) (stamp : Nat) : Prop where
  found : live c (words s b) r = some (k,stamp)
  right : k.rights.manage = true
  enabled : phase c (words s b) (Agile.ident (scheme k.key)) = .enabled
  present : (profileOf c (words s b) (Agile.ident (scheme k.key))).oneTime = Agile.kind (scheme k.key) →
    Agile.present e (scheme k.key) = true

theorem gate_phase {id : Nat} (hash : c.slot = mapSlot) (gate : Gate s b id) :
    phase c (words s b) id = .enabled := by
  obtain ⟨admit,unretired⟩ := gate
  have hera := eraOf_words s b
  unfold phase
  dsimp only
  have r0 : statusRetired.read (statusWords c (words s b) id) = 0 := by
    simp only [statusRetired, statusWords, Field.read, hash, status]
    rw [atOffset, Nat.add_zero]
    simp only [words, Nat.reduceMul, Nat.reducePow] at unretired ⊢
    exact unretired
  have a0 : statusAdmitted.read (statusWords c (words s b) id) = eraOf (words s b) ∨
      (eraOf (words s b) = 1 ∧ id = genesisId) := by
    simp only [statusAdmitted, statusWords, Field.read, hash, status, hera]
    rw [atOffset, Nat.add_zero]
    simp only [words, Nat.reduceMul, Nat.pow_zero, Nat.div_one]
    exact admit
  rw [ite_eq_right (fun h => h r0), ite_eq_left a0]

theorem manager_facts (i : Inspection s b r) (law : ReadLaw c e i) :
    ∃ k stamp, ManagerFacts s b c e r k stamp := by
  have row := law.row
  have gate := i.gate
  have obs := i.observed
  have bit := i.bit
  dsimp only at row
  cases h : live c (words s b) r with
  | none =>
    rw [h] at row
    have one : (rowView s i.state (rowId r)).rights % 2 = 1 := bit
    have zero : (rowView s i.state (rowId r)).rights % 2 = 0 := row
    rw [one] at zero
    exact absurd zero (by decide)
  | some pair =>
    obtain ⟨k,stamp⟩ := pair
    rw [h] at row
    obtain ⟨rights,id⟩ := row
    rw [id] at gate obs
    refine ⟨k,stamp,h,rights.mp bit,?_,law.observe _ id obs⟩
    rw [Gate.state i.same] at gate
    exact gate_phase law.hash gate

theorem manager_of_row {k : Credential} {g : Local.Group}
    (canonical : Canonical m r) (row : Agile.row m r = some (k,g))
    (right : k.rights.manage = true) (enabled : m.catalog (scheme k.key) = .enabled)
    (present : Agile.present e (scheme k.key) = true) :
    Agile.manager e m r = true := by
  obtain ⟨scope,kind⟩ := canonical k g row right
  simp [Agile.manager,row,right,scope,kind,Agile.active,enabled,present]

theorem rowId_actor (s : Sevm) : rowId (actor s) = cdw s 4 := by
  simp only [rowId,actor]
  omega

theorem rowId_witness (s : Sevm) : rowId (witness s) = cdw s 100 := by
  simp only [rowId,witness]
  omega

theorem manager_pair {reads : Agile.Row → Scheme → Prop}
    (call : Retired s b d) (pre : Rep c reads (words s b) m)
    (source : ∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key))
    (survivor : ∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key))
    {i : Inspection s b (actor s)} {j : Inspection s d (witness s)}
    (issuerLaw : ReadLaw c e i) (survivorLaw : ReadLaw c e j)
    (issuerKeys : Canonical m (actor s)) (survivorKeys : Canonical m (witness s))
    (layout : ∀ k g, Agile.row m (actor s) = some (k,g) →
      ∀ v, reads (witness s) v → Lookup s b c m g (witness s) v) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.manager e m (actor s) = true ∧
      (witness s).group ≠ cdw s 36 ∧ Agile.manager e m (witness s) = true := by
  obtain ⟨k,stamp,issuer⟩ := manager_facts i issuerLaw
  have rep := pre _ (scheme k.key) (source _ _ issuer.found)
  obtain ⟨g,row,_⟩ := live_registration rep issuer.found
  have enabled := rep.catalog.symm.trans issuer.enabled
  have mgr := manager_of_row issuerKeys row issuer.right enabled (issuer.present (rep.kindOf enabled))
  obtain ⟨w,_,fact⟩ := manager_facts j survivorLaw
  have covered := survivor _ _ fact.found
  have a := layout k g row _ covered
  have old := pre _ _ covered
  have post := preserve_lookup call old a
  have sep : (witness s).group ≠ cdw s 36 := by
    intro same
    have empty := (retire_group call a.hash same a.eraSlot (a.row 3 (by decide)) (a.hist same)).2.2.2.1
    rw [fact.found] at empty
    contradiction
  have found := fact.found
  rw [other_group call a.hash a.eraSlot a.row (a.rest sep 1 (by decide))] at found
  obtain ⟨_,liveRow,_⟩ := live_registration old found
  have on : m.catalog (scheme w.key) = .enabled := post.catalog.symm.trans fact.enabled
  exact ⟨k,g,row,mgr,sep,manager_of_row survivorKeys liveRow fact.right on (fact.present (post.kindOf on))⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.manager_pair
