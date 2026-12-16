import FlatV.RetireGate

/-! What `_present(id, _profile(id))` establishes about the profile, read in
the abstract layout (`Flat.Storage.profileOf`). A built-in profile carries no
stored words and its adapter is not consulted: the check pins the verifier's
code hash only. Any other profile's adapter and dependency must be plain
accounts (code present, no EIP-7702 delegation) carrying their pinned code. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b u : Devm} {c : Codec}

def DepMatches (b : Devm) (addr hash : B256) : Prop :=
  (addr = 0 ∧ hash = 0) ∨ (addr ≠ 0 ∧ CodeMatches b addr.toAdr hash)

theorem dep_transport {a : Devm} {x hash : B256}
    (eq : a.state = b.state) (h : DepMatches a x hash) : DepMatches b x hash := by
  rcases h with none | ⟨nz,code⟩
  · exact Or.inl none
  · exact Or.inr ⟨nz,code_transport eq code⟩

def ProfileMatches (b : Devm) (p : Profile) : Prop :=
  CodeMatches b (Nat.toB256 p.adapter).toAdr (Nat.toB256 p.runtime) ∧
  DepMatches b (Nat.toB256 p.dependency) (Nat.toB256 p.dependencyRuntime)

theorem ProfileMatches.transport {p : Profile} (h : ProfileMatches u p) (eq : u.state = b.state) :
    ProfileMatches b p :=
  ⟨code_transport eq h.1,dep_transport eq h.2⟩

/-- Neither the adapter nor a nonzero dependency is an EIP-7702 delegation:
a call to either runs the account's own code. -/
def ProfileDirect (b : Devm) (p : Profile) : Prop :=
  getDelegatedCodeAddress (b.getCode (Nat.toB256 p.adapter).toAdr) = none ∧
  (p.dependency ≠ 0 → getDelegatedCodeAddress (b.getCode (Nat.toB256 p.dependency).toAdr) = none)

theorem ProfileDirect.transport {p : Profile} (h : ProfileDirect u p) (eq : u.state = b.state) :
    ProfileDirect b p := by
  have code (x : Adr) : u.getCode x = b.getCode x := by
    unfold Devm.getCode Devm.getAcct
    rw [eq]
  exact ⟨by rw [← code]; exact h.1, fun nz => by rw [← code]; exact h.2 nz⟩

/-- `Profiles.present` on a profile with 160-bit addresses: pinned code for
the adapter and the dependency (or both words zero), and no delegation. -/
theorem presence_check {q : Profile} (_ab : q.adapter < 2^160) (db : q.dependency < 2^160)
    (h : ProfilePresent b q) : ProfileMatches b q ∧ ProfileDirect b q := by
  obtain ⟨pa,ha,dep⟩ := h
  rcases dep with ⟨dz,rz⟩ | ⟨dn,pd,hd⟩
  · refine ⟨⟨plain_matches pa ha,Or.inl ⟨?_,?_⟩⟩,plain_direct pa,fun n => (n dz).elim⟩
    · rw [dz]; rfl
    · rw [← toB256_mod, rz]; rfl
  · refine ⟨⟨plain_matches pa ha,Or.inr ⟨?_,plain_matches pd hd⟩⟩,plain_direct pa,
      fun _ => plain_direct pd⟩
    rw [Ne, toB256_eq_zero_iff, Nat.mod_eq_of_lt (by omega)]
    exact dn

/-- What `_present(id, p)` returning true establishes, by kind of profile. -/
def ObservedMatches (b : Devm) (id : Nat) (p : Profile) : Prop :=
  (builtinCode id ≠ 0 ∧
    extHash b (Nat.toB256 p.dependency).toAdr = Nat.toB256 p.dependencyRuntime) ∨
  (builtinCode id = 0 ∧ ProfileMatches b p ∧ ProfileDirect b p)

instance (b : Devm) (id : Nat) (p : Profile) : Decidable (ObservedMatches b id p) := by
  unfold ObservedMatches ProfileMatches ProfileDirect DepMatches CodeMatches
  infer_instance

theorem ObservedMatches.transport {id : Nat} {p : Profile} (h : ObservedMatches u id p)
    (eq : u.state = b.state) : ObservedMatches b id p := by
  rcases h with ⟨bc,hd⟩ | ⟨bc,m,dr⟩
  · exact Or.inl ⟨bc,(extHash_state eq _).symm.trans hd⟩
  · exact Or.inr ⟨bc,m.transport eq,dr.transport eq⟩

theorem profileWord_bounds (w : Nat → Nat) (id : Nat) :
    (profileWord w id).adapter < 2^160 ∧ (profileWord w id).dependency < 2^160 := by
  unfold profileWord
  split
  · exact builtin_bounds _
  · exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

/-- `profileWord` (the words `_profile` returns) is the abstract layout's
`profileOf` once the codec's slot hash is the mapping-slot hash. -/
theorem profileWord_eq (hash : c.slot = mapSlot) (b : Devm) (a : Adr) (id : Nat) :
    profileWord (sto b a) id = profileOf c (sto b a) id := by
  unfold profileWord profileOf
  split
  · rfl
  · have hm (k : Nat) : sto b a k % 2^256 = sto b a k := Nat.mod_eq_of_lt (sto_lt b a k)
    have hk (k : Nat) : sto b a (k % 2^256) = sto b a k := by unfold sto; rw [toB256_mod]
    simp only [tableAt, tableProfile, atSlot, hash, Field.read, adapter, runtime, dependency,
      dependencyRuntime, parameters, oneTime, profiles, Nat.add_zero, Nat.mul_zero,
      Nat.pow_zero, Nat.div_one, Nat.reduceMul, hm, hk]

theorem presentFor_observed {id : Nat} {p : Profile} (ab : p.adapter < 2^160)
    (db : p.dependency < 2^160) (h : PresentFor b id p) : ObservedMatches b id p := by
  rcases h with ⟨bc,hd⟩ | ⟨bc,hp⟩
  · exact Or.inl ⟨bc,hd⟩
  · exact Or.inr ⟨bc,presence_check ab db hp⟩

/-- `active(id)`'s presence part, in the abstract layout. The fork premise is
kept for the callers' argument order; the statement no longer needs it. -/
theorem observed_profile {id : Nat} (_fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (obs : Observed s b id) :
    ObservedMatches b id (profileOf c (sto b s.currentTarget) id) := by
  rw [← profileWord_eq hash]
  obtain ⟨ab,db⟩ := profileWord_bounds (sto b s.currentTarget) id
  exact presentFor_observed ab db obs

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.observed_profile
#print axioms Blanc.Lift.FlatSafeOwner.presence_check
