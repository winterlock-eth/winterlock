import FlatV.VerifierKey

/-! The adapter, dependency and parameter word observed after the
presence check come from this key's registered profile. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b u v d : Devm} {c : Codec} {M : Mem}

/-- Read exactly the six profile fields through the deployed mapping slot. -/
def evmProfile (s : Sevm) (b : Devm) (id : Nat) : Profile :=
  let p := atSlot (words s b) (mapSlot id profiles.slot)
  ⟨adapter.read p, runtime.read p, dependency.read p, dependencyRuntime.read p,
    parameters.read p, decide (oneTime.read p ≠ 0)⟩

theorem profileOf_evm (id : Nat) (hash : c.slot = mapSlot) :
    profileOf c (words s b) id = evmProfile s b id := by
  unfold profileOf
  rw [hash]
  rfl

structure ProfileRead (m : Mem) (ptr : B256) (p : Profile) : Prop where
  free : Space m abiSpace
  target : (adapterAt m ptr).1.toB256 = Nat.toB256 p.adapter
  dep : (depAt m ptr).1.toB256 = Nat.toB256 p.dependency
  params : (paramsAt m ptr).1.toB256 = Nat.toB256 p.parameters
  fits : p.dependency < 2^160

theorem profile_read {f id G : Nat} {S : List B256}
    (same : u.getStor = b.getStor)
    (room : Room M f (192+abiSpace))
    (keep : MemKeep (St v S (profileImage s u M (Nat.toB256 f) (mapSlot id 4)) G) d) :
    ProfileRead d.memory (Nat.toB256 f) (evmProfile s b id) := by
  have wf := room.wf
  have lo := room.low
  have hi := room.high
  have slot (i : Nat) : words s b (i % 2^256) = words s b i := by
    unfold words sto
    rw [toB256_mod]
  have mask (i : Nat) : (2^160-1) &&& i = i % 2^160 := by rw [Nat.and_comm,and_low_mask]
  have value (i : Nat) : words s b i % 2^256 = words s b i := Nat.mod_eq_of_lt (sto_lt ..)
  refine ⟨⟨_,keptRoom keep (profileRoom room s u _)⟩,?_,?_,?_,?_⟩
  case refine_4 =>
    exact Nat.mod_lt _ (by decide : 0 < 2^160)
  all_goals
    simp only [paramsAt,depAt,adapterAt,read_snd,read_extend,add_eq,toNat_toB256',
      Nat.mod_eq_of_lt (by omega : f < 2^256),Nat.mod_eq_of_lt (by omega : f+64 < 2^256),
      Nat.mod_eq_of_lt (by omega : f+128 < 2^256)]
    rw [show ∀ i, (d.memory.read i 32).1.toB256 =
        ((profileImage s u M (Nat.toB256 f) (mapSlot id 4)).read i 32).1.toB256 from fun _ => keptWord keep]
    simp only [evmProfile,profiles,adapter,dependency,parameters,Field.read,atSlot,Nat.add_zero,
      Nat.mul_zero,Nat.pow_zero,Nat.div_one,slot,show 8*32 = 256 by decide,show 8*20 = 160 by decide,value]
    unfold profileImage
    simp only [mask,sto_of_stor (congrFun same)]
    onorm
    mem_simp
    rfl

theorem invocation_profile {k : Credential} (hash : c.slot = mapSlot) (x : Invocation s b)
    (key : KeyRead x.result.memory (keyPtr x.row x.ptr).1.toB256
      (Agile.ident (scheme k.key)) (keyMaterial k.key) 0) :
    ProfileRead x.after.memory (profileFree x.result.memory (keyPtr x.row x.ptr).1.toB256).1.toB256
      (keyProfile s b c k) := by
  obtain ⟨u,v,gas,t,tail,us,_,pr,_,_⟩ := x.profile
  obtain ⟨f,fp,room⟩ := key.next
  rw [key.slot,fp] at pr
  rw [fp,keyProfile,profileOf_evm _ hash]
  exact profile_read (us.trans (x.storage.trans x.same)) room (presence_memory pr)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation_profile
