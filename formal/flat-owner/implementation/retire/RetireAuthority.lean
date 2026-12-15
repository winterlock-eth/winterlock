import FlatV.RetireModel

/-! Interpretation of the manager reads. The query about the survivor is
answered from the final storage image. No assumption about its group. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}


/-- Name the row and profile observations made by an individual call.
Memory laws below are local to these witnesses. -/
structure Inspection (s : Sevm) (b : Devm) (r : Agile.Row) where
  state : Devm
  ptr : B256
  same : state.getStor = b.getStor
  read : RowRead s state (Nat.toB256 (rowId r)) ptr
  bit : Nat.toB256 1 &&& (rightsAt state ptr).1.toB256 ≠ 0
  gate : Gate s state (idAt state ptr).toNat
  observed : Observed s state (idAt state ptr).toNat

theorem inspect (h : Manager s b (Nat.toB256 (rowId r))) : Nonempty (Inspection s b r) := by
  obtain ⟨u,p,eq,read,bit,gate,obs⟩ := h
  exact ⟨u,p,eq,read,bit,gate,obs⟩

/-- Remaining memory and profile obligations for a row lookup. A deleted
row has zero rights. The observer relates a successful profile check on the
six loaded words to the pinned descriptor, code and dependencies. -/
structure ReadLaw (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop where
  hash : c.slot = mapSlot
  row : let u := i.state
        let p := i.ptr
        match live c (words s b) r with
        | none => Nat.toB256 1 &&& (rightsAt u p).1.toB256 = 0
        | some (k,_) =>
          (Nat.toB256 1 &&& (rightsAt u p).1.toB256 ≠ 0 ↔ k.rights.manage = true) ∧
            (idAt u p).toNat = Agile.ident (scheme k.key)
  observe : ∀ v, (idAt i.state i.ptr).toNat = Agile.ident v → Observed s i.state (Agile.ident v) →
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

theorem manager_facts (i : Inspection s b r) (law : ReadLaw c e i) :
    ∃ k stamp, ManagerFacts s b c e r k stamp := by
  have row := law.row
  have gate := i.gate
  have obs := i.observed
  have eq := i.same
  cases h : live c (words s b) r with
  | none => rw [h] at row; exact (i.bit row).elim
  | some pair =>
    obtain ⟨k,stamp⟩ := pair
    rw [h] at row
    obtain ⟨rights,id⟩ := row
    rw [id] at gate obs
    refine ⟨k,stamp,h,rights.mp i.bit,?_,law.observe _ id obs⟩
    obtain ⟨admitEq,retireEq⟩ := gate
    simp only [sto_of_stor (congrFun eq)] at admitEq retireEq
    simp only [phase, words, law.hash, retired, admitted, era, Field.read, Nat.div_one,
      Nat.reduceMul, Nat.reducePow] at *
    simp [retireEq,admitEq]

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
    have empty := (retire_group call a.hash same a.eraSlot (a.row 4 (by decide)) (a.hist same)).2.2.2.1
    rw [fact.found] at empty
    contradiction
  have found := fact.found
  rw [other_group call a.hash a.eraSlot a.row (a.rest sep 1 (by decide))] at found
  obtain ⟨_,liveRow,_⟩ := live_registration old found
  have on : m.catalog (scheme w.key) = .enabled := post.catalog.symm.trans fact.enabled
  exact ⟨k,g,row,mgr,sep,manager_of_row survivorKeys liveRow fact.right on (fact.present (post.kindOf on))⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.manager_pair
