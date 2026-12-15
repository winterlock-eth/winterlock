import FlatV.EditEnvironment
import FlatV.EditProof
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- Expose the successful call site so that the byte-identity and
ordinary-dispatch premises refer to the world where the adapter ran. -/
def LsfCheck (s : Sevm) (b : Devm) (k : SigningKey) (role field : Nat) : Prop :=
  let p := evmProfile s b k.id
  let digest := editHash s (sto b s.currentTarget) role
  let sig := s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0
  ∃ after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInput p k.material digest sig) (toU8 (be 32 1)) ∧
    (LsfPins s after p → sig.length = 4660 ∧
      LeanSphincsF.verify LsfEvm.Hk (be 32 k.material) (be 32 digest) (sig.map UInt8.toNat) = true)

theorem Accepted.lsf {k : SigningKey} {role field : Nat}
    (fork : CoveredFork s.benvStat.fork) (height : k.height = 0)
    (accepted : Accepted s b k role field) : LsfCheck s b k role field := by
  obtain ⟨_,cap,after,same,matched,reply⟩ := accepted
  rw [height] at reply
  refine ⟨after,same,matched,reply,?_⟩
  intro pins
  apply adapter_lsf_verify fork pins _ reply
  rw [sliceD_length]
  exact cap

/-- All edits need a grant. For an issuer with height zero, the exact
leanSphincs-f runtimes imply reference acceptance of that grant. -/
theorem grant_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (height : (issuerKey s b).height = 0) (run : Exec 0 s b (.ok d)) :
    LsfCheck s b (issuerKey s b) 0 260 :=
  (edit_grant image fresh fork sel run).2.lsf fork height

/-- A new reusable key also proves possession over its own digest.
Enrollment provides the zero height here. -/
theorem possession_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (reusable : oneTimeByte s b (keyWord s 68 0) = 0)
    (run : Exec 0 s b (.ok d)) : LsfCheck s b (proposedKey s) 1 292 := by
  obtain ⟨_,same,v,_,pos,_⟩ := edit_path image fresh fork sel nz run
  have kind := v.kind
  unfold EnrollmentKind oneTimeByte at kind
  rw [sto_of_stor (congrFun same)] at kind
  have zero := (kind.resolve_left (fun h => h.1 reusable)).2.1
  have answer := (pos.resolve_right (fun h => h.1 zero)).2
  exact (answer.accepted fork).lsf fork zero

/-- The same adapter theorem discharges the interpretation obligation
for either edit role. Code identity is a deployment premise, separate
from the code-hash comparisons made by the contract. -/
theorem sound_lsf {e : Flat.Agile.Env} {k : Flat.Credential} {digest : Nat}
    {statement : Flat.Agile.Statement}
    (fork : CoveredFork s.benvStat.fork)
    (reusable : Flat.Agile.kind (Flat.Policy.scheme k.key) = false)
    (pins : ∀ (u : Devm), u.getStor = b.getStor →
      ProfileMatches u (evmProfile s b (signing k).id) → LsfPins s u (evmProfile s b (signing k).id))
    (model : e.verify k.key statement =
      LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 digest)) :
    SoundFor s b e k digest statement := by
  intro u sig same checked bound yes
  have height : keyHeight k.key = 0 := by
    cases key : k.key <;> simp [key,Flat.Policy.scheme,Flat.Agile.kind,keyHeight] at reusable ⊢
  rw [height] at yes
  rw [model]
  exact (adapter_lsf_verify fork (pins u same checked) bound yes).2

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.grant_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Edit.possession_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Edit.sound_lsf
#eval Blanc.Lift.FlatSafeOwner.Edit.selector
