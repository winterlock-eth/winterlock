import FlatV.InstallClean
import FlatV.D6Verifier
import FlatV.AdapterChild
import WotsEvm.Live

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {seed index digest root height : Nat} {proof : Bytes}

private theorem selector (data : s.data = verifierInput seed index digest proof) :
    WotsEvm.cdWord s 0 >>> 224 = 0x1a926dff := by
  have sel : s.data.sliceD 0 4 0 = toU8 (be 4 0x1a926dff) := by
    have hs : (toU8 (be 4 0x1a926dff)).length = 4 := by rw [toU8_length,be_length]
    simp only [data,verifierInput,toU8_append,List.append_assoc,List.sliceD,List.drop_zero]
    rw [List.takeD_eq_take _ (by rw [List.length_append,hs]; omega),List.take_left' hs]
  have lt := Bytes.toNat_lt (s.data.sliceD (0+4) 28 0)
  rw [sliceD_length,show 256^28 = (2:Nat)^224 by decide] at lt
  rw [WotsEvm.cdWord,dataWord_eq,Nat.mod_eq_of_lt (by decide : 0 < 2^256),
    OwnerEvm.toNat_toB256',Nat.mod_eq_of_lt (cdw_lt ..),Nat.shiftRight_eq_div_pow]
  unfold cdw
  rw [List.sliceD_split _ _ 4 0 28,sel,toNat_append,sliceD_length,
    show 256^28 = (2:Nat)^224 by decide,Nat.mul_comm,Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt lt,Nat.add_zero]
  decide

/-- The canonical dynamic argument excludes the ABI padding. Passing the
exact D6 proof into the ordinary verifier returns the reference word. -/
theorem verifier_runs (fork : CoveredFork s.benvStat.fork)
    (seedBound : seed < 2^128) (indexBound : index < 2^64) (digestBound : digest < 2^256)
    (heightBound : height ≤ 64) (len : proof.length = 1176 + 24*height)
    (ok : Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest proof = .word root) :
    Runs s WotsVerifierD6.code (verifierInput seed index digest proof)
      (toU8 (be 32 root)) (49843 + 261*height) := by
  intro msg image data rules value gas
  let child := initSevm msg
  have covered : CoveredFork child.benvStat.fork := by
    change CoveredFork msg.benv.stat.fork
    rwa [rules]
  obtain ⟨param,sd,idx,md,sig,short,off,sz⟩ :=
    verifier_decoded (s := child) seedBound indexBound digestBound (by omega) data
  have span : 196 + proof.length ≤ child.data.length := by
    change 196 + proof.length ≤ msg.data.length
    rw [data]
    simp only [verifierInput,List.length_append,toU8_length,be_length]
    omega
  have checks : WotsEvm.Checked child := by
    refine ⟨value,selector data,by omega,by rw [param]; decide,
      by rw [WotsEvm.seedOf,sd]; exact seedBound,by rw [WotsEvm.kiOf,idx]; exact indexBound,
      by omega,by omega,by omega,by omega,by omega,by omega⟩
  have levels : WotsEvm.nLOf child = height := by rw [WotsEvm.nLOf,sz,len]; omega
  obtain ⟨post,w,⟨run⟩,_,result,out,left⟩ := WotsEvm.succeeds (sevm := child)
    (pre := initDevm msg) (g := msg.gas - (49843+261*height)) WotsEvm.Hk rfl image
    ⟨rfl,rfl⟩ short checks ⟨covered.rules_push0,covered.rules_shifts⟩
    (by change msg.gas = _; rw [levels]; omega)
  rw [param,sd,idx,md,sig,ok] at result
  cases result
  refine ⟨post,⟨run⟩,?_,out.trans (toBytes_toB256 _),left⟩
  exact Init.Member.error_eq (by decide +kernel) covered
    (lift_sound_noExec WotsVerifierD6.cert_check (sevm := child) image WotsEvm.noExec run)

end Blanc.Lift.D6Profile
