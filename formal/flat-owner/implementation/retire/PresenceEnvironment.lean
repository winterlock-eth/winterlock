import FlatV.PresenceProfile

/-! Interpretation of one observed profile in the abstract environment.
The owner checks the code at use (`_present`). The registration invariant
links the profile to its ID at admission. For a built-in profile the
observation is the pinned verifier's code hash, as in the model's
`Flat.Builtin.presentAt`. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b u : Devm} {c : Codec} {e : Agile.Env}

def profileFormat := Hk ("Winterlock.profile.v1".toUTF8.data.toList.map UInt8.toNat)

def profileHash (p : Profile) :=
  Hk (be 32 profileFormat ++ be 32 p.adapter ++ be 32 p.runtime ++ be 32 p.dependency ++
    be 32 p.dependencyRuntime ++ be 32 p.parameters ++ be 32 (if p.oneTime then 1 else 0))

/-- The abstract dependency field packs the address and hash. The ABI
digest below splits them into separate words exactly as in Profiles.id. -/
def profileDescriptor (p : Profile) : Agile.Descriptor :=
  ⟨p.oneTime,p.adapter,p.runtime,p.dependencyRuntime + 2^256 * p.dependency,profileFormat,p.parameters⟩

def descriptorHash (x : Agile.Descriptor) :=
  Hk (be 32 x.format ++ be 32 x.adapter ++ be 32 x.codeHash ++ be 32 (x.dependencies / 2^256) ++
    be 32 (x.dependencies % 2^256) ++ be 32 x.parameters ++ be 32 (if x.oneTime then 1 else 0))

theorem descriptor_hash {p : Profile} (lt : p.dependencyRuntime < 2^256) :
    descriptorHash (profileDescriptor p) = profileHash p := by
  simp only [descriptorHash,profileDescriptor,profileHash,Nat.add_mul_div_left _ _ (by decide : 0 < 2^256),
    Nat.add_mul_mod_self_left,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_add]
  rfl

/-- What the owner observes about profile `id` read as `p` in state `b`:
the descriptor when `_present` accepts it (`ObservedMatches`), else nothing. -/
def observeProfile (b : Devm) (id : Nat) (p : Profile) : Option Agile.Descriptor :=
  if ObservedMatches b id p then some (profileDescriptor p) else none

/-- Only the observed ID needs to be registered and interpreted. The
observation equation requires failure when a required runtime is missing
or changed. None of these assumptions mentions the helper's verdict. -/
structure ProfileEnvironmentAt (e : Agile.Env) (u : Devm) (id : Nat) (p : Profile) : Prop where
  registered : profileHash p = id
  digest : e.digest (profileDescriptor p) = descriptorHash (profileDescriptor p)
  observe : ∀ v, id = Agile.ident v → e.observe v = observeProfile u id p

/-- A profile that `_present` accepted is present in the abstract
environment for every scheme with its ID and form. -/
theorem profile_law_at {id : Nat} {p : Profile} (env : ProfileEnvironmentAt e u id p)
    (lt : p.dependencyRuntime < 2^256) (obs : ObservedMatches u id p) :
    ∀ v, id = Agile.ident v → p.oneTime = Agile.kind v → Agile.present e v = true := by
  intro v hid kind
  rw [Agile.present,env.observe v hid,observeProfile]
  simp only [obs,↓reduceIte,Option.any_some,decide_eq_true_eq]
  exact ⟨kind,env.digest.trans ((descriptor_hash lt).trans (env.registered.trans hid))⟩

/-- Every profile the owner reads has a 256-bit dependency hash. -/
theorem profileOf_lt (c : Codec) (b : Devm) (a : Adr) (id : Nat) :
    (profileOf c (sto b a) id).dependencyRuntime < 2^256 := by
  unfold profileOf
  split
  · unfold builtinProfile
    split
    · decide
    · split <;> decide
  · exact Nat.mod_lt _ (by decide)

/-- `active(id)` read in the abstract layout and environment: an observed
profile is present for every scheme with its ID and form. -/
theorem observed_law {id : Nat} (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (env : ProfileEnvironmentAt e b id (profileOf c (sto b s.currentTarget) id))
    (obs : Observed s b id) :
    ∀ v, id = Agile.ident v → (profileOf c (sto b s.currentTarget) id).oneTime = Agile.kind v →
      Agile.present e v = true :=
  profile_law_at env (profileOf_lt c b _ id) (observed_profile fork hash obs)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.observed_law
