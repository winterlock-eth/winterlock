import FlatV.SignProof
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm} {b d : Devm}

/-- Pin both runtimes in the world that answered the verifier call.
The reference signature covers the approval digest of the selected row. -/
def LsfCheck (s : Sevm) (b : Devm) : Prop :=
  let r := voter s b
  let p := evmProfile s b r.id
  let digest := signedDigest s b
  let sig := signature s
  ∃ after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInput p r.material digest sig) (toU8 (be 32 1)) ∧
    (LsfPins s after p → sig.length = 4660 ∧
      LeanSphincsF.verify LsfEvm.Hk (be 32 r.material) (be 32 digest) (sig.map UInt8.toNat) = true)

/-- Both signature selectors use index zero for a reusable voter. -/
theorem signed_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height = 0) (run : Exec 0 s b (.ok d)) : LsfCheck s b := by
  obtain ⟨env,_,_,idx,rule,post⟩ := signed_path image fresh fork sel run
  have zero := (rule.resolve_right (fun tree => tree.1 height)).2.2
  subst idx
  obtain ⟨_,after,same,matched,reply⟩ := (post (by decide)).1
  rw [height] at reply
  refine ⟨after,same,matched,reply,?_⟩
  intro pins
  apply adapter_lsf_verify fork pins _ reply
  rw [signature,sliceD_length]
  exact env.limit

end Blanc.Lift.FlatSafeOwner.Sign
