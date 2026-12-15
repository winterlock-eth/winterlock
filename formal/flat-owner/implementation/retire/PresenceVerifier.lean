import FlatV.PresenceProfile
import FlatV.VerifierPayload

/-! The verifier performs its own presence check. Link the stored code
at that check to the world used for STATICCALL. EIP-7702 delegation
can change the code used by the child message. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}

theorem verifier_code (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    ProfileMatches x.after (keyProfile s b c k) := by
  have key := invocation_key fork call hash x rep row kind
  obtain ⟨u,v,gas,t,tail,us,_,pr,ok,_⟩ := x.profile
  obtain ⟨f,fp,room⟩ := key.next
  rw [key.slot,fp] at pr
  have room' : Room (profileFree x.result.memory (keyPtr x.row x.ptr).1.toB256).2 f 192 := by
    obtain ⟨wf,ptr,lo,hi⟩ := room
    exact ⟨wf,ptr,lo,by omega⟩
  obtain ⟨state,matched⟩ := profile_run fork hash room' pr ok
  have same : words s u = words s b :=
    funext (sto_of_stor (congrFun (us.trans (x.storage.trans x.same))) s.currentTarget)
  rw [same] at matched
  exact matched.transport state.symm

/-- This extra premise excludes delegation for the adapter. It gives
the direct message's code bytes, without claiming that the adapter
consults its dependency or implements the intended signature scheme. -/
theorem verifier_direct (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false)
    (direct : getDelegatedCodeAddress
      (x.after.getCode (Nat.toB256 (keyProfile s b c k).adapter).toAdr) = none) :
    let p := keyProfile s b c k
    let a := (Nat.toB256 p.adapter).toAdr
    let input := adapterInput p (keyMaterial k.key) (modelHash s c m g) (proofBytes s)
    ProfileMatches x.after p ∧
    ∃ (parent child : Devm) (xl : Xlot) (gas : Nat), parent.state = x.after.state ∧
      Xlot.Filled xl ∧ ProcessMessage
        (callMsg s parent gas 0 s.currentTarget a a true true input (x.after.getCode a) false)
        xl (.ok child) ∧ child.error.isSome = false ∧ child.output = toU8 (be 32 1) := by
  refine ⟨verifier_code fork call hash x rep row kind,?_⟩
  obtain ⟨parent,child,xl,dp,na,code,gas,state,choice,filled,msg,ok,out⟩ :=
    verifier_payload fork call hash x rep target row kind
  rcases choice with ⟨_,rfl,rfl,rfl⟩ | ⟨_,delegated,_⟩
  · exact ⟨parent,child,xl,gas,state,filled,msg,ok,out⟩
  · rw [direct] at delegated
    cases delegated

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.verifier_code
#print axioms Blanc.Lift.FlatSafeOwner.verifier_direct
