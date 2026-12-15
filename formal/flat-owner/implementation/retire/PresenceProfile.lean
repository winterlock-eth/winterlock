import FlatV.PresenceCheck
import FlatV.VerifierProfile

/-! Interpret the four checked words in the six-word profile image.
The fields are read from the mapping rooted at slot 4. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b u v d : Devm} {c : Codec} {M : Mem}

def ProfileMatches (b : Devm) (p : Profile) : Prop :=
  CodeMatches b (Nat.toB256 p.adapter).toAdr (Nat.toB256 p.runtime) ∧
  DepMatches b (Nat.toB256 p.dependency) (Nat.toB256 p.dependencyRuntime)

private theorem maskAddress {x : Nat} {p : B256}
    (hx : x < 2^160) (h : mword M p.toNat = Nat.toB256 x) :
    addrWord M p = Nat.toB256 x := by
  rw [addrWord,h,and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt hx]

private theorem profileWords {f id : Nat} (room : Room M f 192) :
    let p := evmProfile s b id
    let m := profileImage s b M (Nat.toB256 f) (mapSlot id 4)
    addrWord m (Nat.toB256 f) = Nat.toB256 p.adapter ∧
    mword m (Nat.toB256 f + Nat.toB256 32).toNat = Nat.toB256 p.runtime ∧
    addrWord m (Nat.toB256 f + Nat.toB256 64) = Nat.toB256 p.dependency ∧
    mword m (Nat.toB256 f + Nat.toB256 96).toNat = Nat.toB256 p.dependencyRuntime := by
  have wf := room.wf
  have lo := room.low
  have hi := room.high
  have slot (i : Nat) : words s b (i % 2^256) = words s b i := by
    unfold words sto
    rw [toB256_mod]
  have mask (i : Nat) : (2^160-1) &&& i = i % 2^160 := by rw [Nat.and_comm,and_low_mask]
  have value (i : Nat) : words s b i % 2^256 = words s b i := Nat.mod_eq_of_lt (sto_lt ..)
  dsimp only
  refine ⟨maskAddress (Nat.mod_lt _ (by decide : 0 < 2^160)) ?_,?_,
    maskAddress (Nat.mod_lt _ (by decide : 0 < 2^160)) ?_,?_⟩
  all_goals
    simp only [evmProfile,profiles,adapter,dependency,runtime,dependencyRuntime,Field.read,atSlot,
      Nat.add_zero,Nat.mul_zero,Nat.pow_zero,Nat.div_one,slot,show 8*32 = 256 by decide,
      show 8*20 = 160 by decide,value]
    unfold profileImage mword
    simp only [mask]
    onorm
    mem_simp
    rfl

theorem evm_profile_run {f id G : Nat} {tag : B256} {S : List B256}
    (fork : CoveredFork s.benvStat.fork)
    (room : Room M f 192) (run : SFunc.Run prog s (St v (Nat.toB256 f :: tag :: S)
      (profileImage s u M (Nat.toB256 f) (mapSlot id 4)) G) t_14bd_c101 (.returned d))
    (ok : Good d) : d.state = v.state ∧ ProfileMatches v (evmProfile s u id) := by
  obtain ⟨eq,a,p⟩ := presence_run fork run ok
  obtain ⟨addr,rt,dep,drt⟩ := profileWords (s := s) (b := u) (id := id) room
  rw [addr,rt] at a
  rw [dep,drt] at p
  exact ⟨eq,a,p⟩

theorem profile_run {f id G : Nat} {tag : B256} {S : List B256}
    (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (room : Room M f 192) (run : SFunc.Run prog s (St v (Nat.toB256 f :: tag :: S)
      (profileImage s u M (Nat.toB256 f) (mapSlot id 4)) G) t_14bd_c101 (.returned d))
    (ok : Good d) : d.state = v.state ∧ ProfileMatches v (profileOf c (words s u) id) := by
  rw [profileOf_evm id hash]
  exact evm_profile_run fork room run ok

theorem ProfileMatches.transport {p : Profile} (h : ProfileMatches u p) (eq : u.state = b.state) :
    ProfileMatches b p :=
  ⟨code_transport eq h.1,dep_transport eq h.2⟩

theorem observed_profile {id : Nat} (fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (obs : Observed s b id) :
    ProfileMatches b (profileOf c (words s b) id) := by
  obtain ⟨_,_,_,eq,room,_,_,_,_,run,ok⟩ := obs
  exact (profile_run fork hash room run ok).2.transport eq

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.observed_profile
