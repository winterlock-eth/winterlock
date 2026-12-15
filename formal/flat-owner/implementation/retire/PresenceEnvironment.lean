import FlatV.PresenceProfile

/-! Interpretation of one inspected profile in the abstract environment.
The owner checks the stored code at use. The registration invariant
links the profile to its ID at admission. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b : Devm} {r : Agile.Row} {c : Codec} {e : Agile.Env}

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

def observeProfile (b : Devm) (p : Profile) : Option Agile.Descriptor :=
  letI : Decidable (ProfileMatches b p) := by
    unfold ProfileMatches DepMatches CodeMatches
    infer_instance
  if ProfileMatches b p then some (profileDescriptor p) else none

def inspectedProfile (c : Codec) (i : Inspection s b r) :=
  profileOf c (words s b) (idAt i.state i.ptr).toNat

/-- Only the inspected ID needs to be registered and interpreted. The
observation equation requires failure when a required runtime is missing
or changed. None of these assumptions mentions the helper's verdict. -/
structure ProfileEnvironment (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop where
  registered : profileHash (inspectedProfile c i) = (idAt i.state i.ptr).toNat
  digest : e.digest (profileDescriptor (inspectedProfile c i)) =
    descriptorHash (profileDescriptor (inspectedProfile c i))
  observe : ∀ v, (idAt i.state i.ptr).toNat = Agile.ident v →
    e.observe v = observeProfile i.state (inspectedProfile c i)

theorem inspection_profile (i : Inspection s b r) (fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) : ProfileMatches i.state (inspectedProfile c i) := by
  have same : words s i.state = words s b := funext (sto_of_stor (congrFun i.same) s.currentTarget)
  have matched := observed_profile fork hash i.observed
  rw [same] at matched
  exact matched

theorem profile_law {i : Inspection s b r} (fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (env : ProfileEnvironment c e i) : ProfileLaw c e i := by
  intro v id _ kind
  rw [← id] at kind
  have lt : (inspectedProfile c i).dependencyRuntime < 2^256 :=
    Nat.mod_lt _ (by decide : 0 < 2^256)
  rw [Agile.present,env.observe v id,observeProfile]
  simp only [inspection_profile i fork hash,↓reduceIte,Option.any_some,decide_eq_true_eq]
  exact ⟨kind,env.digest.trans ((descriptor_hash lt).trans (env.registered.trans id))⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.profile_law
