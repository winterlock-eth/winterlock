import FlatV.AdapterForward
import OwnerEvm.Callee

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Bytecode property for the Solidity adapter, restricted to
the canonical management calls. A true return from a fresh static frame
must come from a successful nested STATICCALL over the same world with
the specified calldata slices. No particular nested return bytes or
signature validity are assumed here. -/
def ForwardsPacked (image : ByteArray) : Prop :=
  ∀ (msg : Msg) (post : Devm) (p : Profile) (material digest : Nat) (sig : Bytes),
    sig.length ≤ 32768 → CoveredFork msg.benv.stat.fork →
    msg.code = image → msg.value = 0 → msg.isStatic = true →
    msg.data = adapterInput p material digest sig →
    Exec 0 (initSevm msg) (initDevm msg) (.ok post) →
    post.output = toU8 (be 32 1) →
    ∃ out, StaticAnswered (initSevm msg) (initDevm msg) (adapterDependency msg.data)
      (adapterPacked msg.data) out

/-- The actual outer call enters the adapter with the original code
bindings. Follow its forwarding behavior to the dependency with the
canonical key, digest and unpadded proof. -/
theorem forwards_of_run {s : Sevm} {b : Devm} {image : ByteArray}
    {p : Profile} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (forward : ForwardsPacked image)
    (code : b.getCode (Nat.toB256 p.adapter).toAdr = image)
    (plain : getDelegatedCodeAddress image = none)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.adapter).toAdr = false)
    (bound : sig.length ≤ 32768)
    (answer : StaticAnswered s b (Nat.toB256 p.adapter).toAdr
      (adapterInput p key digest sig) (toU8 (be 32 1))) :
    ∃ (child : Sevm) (pre : Devm) (out : Bytes), child.benvStat = s.benvStat ∧ pre.getCode = b.getCode ∧
      StaticAnswered child pre (Nat.toB256 p.dependency).toAdr
        (toU8 (be 32 key) ++ toU8 (be 32 digest) ++ sig) out := by
  obtain ⟨msg,imageEq,data,stat,state,value,static,post,⟨run⟩,output⟩ :=
    OwnerEvm.StaticAnswered.runWithState answer (by rw [code]; exact plain) ordinary
  obtain ⟨out,yes⟩ :=
    forward msg post p key digest sig bound (by rw [stat]; exact fork) (imageEq.trans code) value static data run output
  rw [data,adapter_dependency,adapter_packed _ _ _ bound] at yes
  refine ⟨initSevm msg,initDevm msg,out,stat,?_,yes⟩
  funext a
  unfold Devm.getCode Devm.getAcct
  rw [state]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.forwards_of_run
