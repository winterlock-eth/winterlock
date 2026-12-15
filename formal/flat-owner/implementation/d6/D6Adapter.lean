import FlatV.D6Dispatch
import FlatV.D6Reference
import FlatV.D6Bind
import FlatV.D6Root
import FlatV.D6Forward

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem accepted {s : Sevm} {b d : Devm} {p : Profile} {key digest index height : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (verifier : b.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (canon : Canonical s p key digest index height sig)
    (dep : p.dependency < 2^160) (dig : digest < 2^256) (idx : index < 2^64) (depth : height < 2^8)
    (bound : sig.length ≤ 32768)
    (run : Exec 0 s b (.ok d)) (out : d.output = toU8 (be 32 1)) :
    D6Valid p key digest index height sig := by
  obtain ⟨_,_,_,_,_,wf,fp,ok,path⟩ := dispatch image fresh canon run out
  obtain ⟨params,lo,hi,limit,len,_,q⟩ := bounds canon depth idx ok path
  obtain ⟨sd,_,q⟩ := readKey q
  obtain ⟨nonzero,aligned,_,q⟩ := rootChecked ok q
  obtain ⟨keyEq,_,_,wf,fp,q⟩ := D6Profile.bind wf fp sd ok q
  obtain ⟨out,answer,head⟩ := forward fork canon dep idx bound len sd wf fp ok q
  refine ⟨params,lo,hi,limit,len,_,_,cdw_lt s 260,nonzero,aligned,sd,
    canon.material.symm.trans keyEq,(canon.split len).1,?_⟩
  have size : (sig.drop 64).length ≤ 32768 := by rw [List.length_drop]; omega
  obtain ⟨w,result,small,bytes⟩ := verifier_of_answer verifier ordinary sd idx dig size answer
  have full : (toU8 (be 32 w)).length = 32 := by rw [toU8_length,be_length]
  rw [bytes,List.take_of_length_le full.le,toBytes_toB256] at head
  have same := congrArg (fun x : Bytes => x.toB256.toNat) head
  simp only [toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (cdw_lt ..)] at same
  rw [← same]
  exact result

end Blanc.Lift.D6Profile

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false

theorem adapter_d6_verify {s : Sevm} {b : Devm} {p : Profile} {key digest index height : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (pins : D6Pins s b p)
    (dep : p.dependency < 2^160) (params : p.parameters < 2^256) (material : key < 2^256)
    (dig : digest < 2^256) (idx : index < 2^64) (depth : height < 2^8) (bound : sig.length ≤ 32768)
    (answer : StaticAnswered s b (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p key digest index height sig) (toU8 (be 32 1))) :
    D6Valid p key digest index height sig := by
  have plain : getDelegatedCodeAddress (b.getCode (Nat.toB256 p.adapter).toAdr) = none := by
    have size : D6Profile.code.size ≠ 23 := by decide +kernel
    rw [pins.adapter]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun valid => size valid.1)]
  obtain ⟨msg,image,data,stat,state,_,_,post,⟨run⟩,out⟩ :=
    OwnerEvm.StaticAnswered.runWithState answer plain pins.ordinary
  have same : (initDevm msg).getCode = b.getCode := by
    funext a
    unfold Devm.getCode Devm.getAcct
    rw [state]
  change (initSevm msg).benvStat = s.benvStat at stat
  have canon := D6Profile.canonical (s := initSevm msg) dep params material dig idx depth bound data
  exact D6Profile.accepted (s := initSevm msg) (by rw [stat]; exact fork) (image.trans pins.adapter)
    ⟨rfl,rfl⟩ (by rw [same]; exact pins.verifier) (by rw [stat]; exact pins.dependency)
    canon dep dig idx depth bound run out

end Blanc.Lift.FlatSafeOwner
