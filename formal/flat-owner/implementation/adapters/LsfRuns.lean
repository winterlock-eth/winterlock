import FlatV.InstallClean
import FlatV.AdapterLsf
import LsfEvm.Live
import OwnerEvm.FwdCall

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {key digest : Nat} {sig : Bytes}

private theorem word_values (x : Nat) :
    (toU8 (be 32 x)).map UInt8.toNat = be 32 x := by
  simp only [toU8,List.map_map]
  conv_rhs => rw [← List.map_id (l := be 32 x)]
  apply List.map_congr_left
  intro b mem
  simp [Nat.mod_eq_of_lt (be_lt 32 x _ mem)]

theorem lsf_length (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest)
    (sig.map UInt8.toNat) = true) : sig.length = 4660 := by
  simp only [LeanSphincsF.verify,Bool.and_eq_true,beq_iff_eq,List.length_map] at ok
  exact ok.1.1

private theorem packed (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest)
    (sig.map UInt8.toNat) = true) :
    LeanSphincsF.verifyCall LsfEvm.Hk
      ((toU8 (be 32 key) ++ toU8 (be 32 digest) ++ sig).map UInt8.toNat) = true := by
  simp only [List.map_append,word_values,LeanSphincsF.verifyCall,Bool.and_eq_true,beq_iff_eq]
  have pairLen : (be 32 key ++ be 32 digest).length = 64 := by
    rw [List.length_append,be_length,be_length]
  constructor
  · rw [List.length_append,pairLen,List.length_map,lsf_length ok]
    rfl
  rw [List.drop_left' pairLen,List.append_assoc,List.take_left' (be_length 32 key),
    LeanSphincsF.slice,List.drop_left' (be_length 32 key),List.take_left' (be_length 32 digest)]
  exact ok

/-- A reference acceptance supplies the exact clean child execution required
by the EVM's STATICCALL rule, including the child's remaining gas. -/
theorem lsf_runs (fork : CoveredFork s.benvStat.fork)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true) :
    Runs s LeanSphincsFVerifier.code (toU8 (be 32 key) ++ toU8 (be 32 digest) ++ sig)
      (toU8 (be 32 1)) 96703 := by
  intro msg image data rules value gas
  have child : CoveredFork (initSevm msg).benvStat.fork := by
    change CoveredFork msg.benv.stat.fork
    rwa [rules]
  obtain ⟨post,⟨run⟩,_,out,left⟩ := LsfEvm.succeeds (sevm := initSevm msg)
    (pre := initDevm msg) (g := msg.gas - 96703) image ⟨rfl,rfl⟩
    ⟨child.rules_push0,child.rules_shifts⟩ value
    (by change LeanSphincsF.verifyCall _ (msg.data.map _) = true; rw [data]; exact packed ok)
    (Nat.sub_add_cancel gas).symm
  refine ⟨post,⟨run⟩,?_,out.trans (toBytes_toB256 _),left⟩
  have lifted := lift_sound_noExec LeanSphincsFVerifier.cert_check
    (sevm := initSevm msg) image LsfEvm.noExec run
  exact Init.Member.error_eq (by decide +kernel) child lifted

end Blanc.Lift.FlatSafeOwner.Live
