import FlatV.ConfigProof
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
variable {s : Sevm} {b d : Devm}

def LsfCheck (s : Sevm) (b : Devm) (k : SigningKey) (digest field : Nat) : Prop :=
    let p := evmProfile s b k.id
    let sig := s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0
    ∃ after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
      StaticAnswered s after (Nat.toB256 p.adapter).toAdr
        (adapterInput p k.material digest sig) (toU8 (be 32 1)) ∧
      (LsfPins s after p → sig.length = 4660 ∧
        LeanSphincsF.verify LsfEvm.Hk (be 32 k.material) (be 32 digest) (sig.map UInt8.toNat) = true)

theorem Approved.lsf {k : SigningKey} {digest field : Nat}
    (fork : CoveredFork s.benvStat.fork) (height : k.height = 0)
    (auth : Approved s b k digest field) : LsfCheck s b k digest field := by
  obtain ⟨_,cap,after,same,matched,reply⟩ := auth
  rw [height] at reply
  refine ⟨after,same,matched,reply,?_⟩
  intro pins
  apply adapter_lsf_verify fork pins _ reply
  rw [sliceD_length]
  exact cap

/-- The adapter used in the configuration authorization belongs to
the current manager. It can differ from the profile being configured. -/
theorem configure_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (height : (issuerKey s b).height = 0) :
    LsfCheck s b (issuerKey s b) (configHash s (words s b) (targetId s)) 260 :=
  (configure image fresh fork sel run).1.approved.lsf fork height

end Blanc.Lift.FlatSafeOwner.Config
