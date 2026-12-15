import FlatV.PackedProof
import FlatV.VerifierPayload
import LsfEvm.Main

/-!
Reusable management with leanSphincs-f. The dependency is the exact
verified runtime. The forwarding theorem covers the direct adapter call.
-/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem word_values (x : Nat) :
    (toU8 (be 32 x)).map UInt8.toNat = be 32 x := by
  simp only [toU8,List.map_map]
  conv_rhs => rw [← List.map_id (l := be 32 x)]
  apply List.map_congr_left
  intro b mem
  simp [Nat.mod_eq_of_lt (be_lt 32 x _ mem)]

private theorem unpack_lsf {key digest : Nat} {sig : Bytes}
    (valid : LeanSphincsF.verifyCall LsfEvm.Hk
      ((toU8 (be 32 key) ++ toU8 (be 32 digest) ++ sig).map UInt8.toNat) = true) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  simp only [List.map_append,word_values,LeanSphincsF.verifyCall,Bool.and_eq_true,beq_iff_eq] at valid
  obtain ⟨len,verify⟩ := valid
  simp only [List.length_append,be_length,List.length_map,LeanSphincsF.SIG_BYTES] at len
  refine ⟨by omega,?_⟩
  have pairLen : (be 32 key ++ be 32 digest).length = 64 := by
    rw [List.length_append,be_length,be_length]
  rw [List.drop_left' pairLen,List.append_assoc,List.take_left' (be_length 32 key),
    LeanSphincsF.slice,List.drop_left' (be_length 32 key),List.take_left' (be_length 32 digest)] at verify
  exact verify

/-- Independent of any outer adapter. Every successful nested answer
from these bytes on the packed input verifies under the indicated key
and digest. Both the returned word and the signature length follow
from the verified runtime. -/
theorem lsf_of_answer {child : Sevm} {pre : Devm} {dep : Adr} {key digest : Nat} {sig out : Bytes}
    (code : pre.getCode dep = LeanSphincsFVerifier.code)
    (ordinary : child.benvStat.rules.isPrecomp dep = false)
    (bound : sig.length ≤ 32768)
    (answer : StaticAnswered child pre dep
      (toU8 (be 32 key) ++ toU8 (be 32 digest) ++ sig) out) :
    out = toU8 (be 32 1) ∧ sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  have plain : getDelegatedCodeAddress (pre.getCode dep) = none := by
    have size : LeanSphincsFVerifier.code.size ≠ 23 := by decide +kernel
    rw [code]
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun valid => size valid.1)]
  obtain ⟨msg,image,data,_,post,⟨run⟩,returned⟩ := OwnerEvm.StaticAnswered.run answer plain ordinary
  have short : (initSevm msg).data.length < 2 ^ 64 := by
    show msg.data.length < _
    rw [data]
    simp only [List.length_append,toU8_length,be_length]
    omega
  obtain ⟨proof,word⟩ :=
    LsfEvm.returns (sevm := initSevm msg) (image.trans code) ⟨rfl,rfl⟩ short run
  refine ⟨returned.symm.trans (word.trans (toBytes_toB256 1)),?_⟩
  change LeanSphincsF.verifyCall LsfEvm.Hk (msg.data.map UInt8.toNat) = true at proof
  rw [data] at proof
  exact unpack_lsf proof

/-- Byte identity and ordinary dispatch at the actual call site. A stored
code hash alone is not a proof of byte identity. -/
structure LsfPins (s : Sevm) (b : Devm) (p : Profile) : Prop where
  adapter : b.getCode (Nat.toB256 p.adapter).toAdr = LeanSphincsProfile.code
  ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.adapter).toAdr = false
  verifier : b.getCode (Nat.toB256 p.dependency).toAdr = LeanSphincsFVerifier.code
  dependency : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false

variable {s : Sevm} {b : Devm}

/-- No abstract environment is needed for this implication. -/
theorem adapter_lsf_verify {p : Profile} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (pins : LsfPins s b p)
    (bound : sig.length ≤ 32768)
    (answer : StaticAnswered s b (Nat.toB256 p.adapter).toAdr
      (adapterInput p key digest sig) (toU8 (be 32 1))) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  have plain : getDelegatedCodeAddress LeanSphincsProfile.code = none := by
    have size : LeanSphincsProfile.code.size ≠ 23 := by decide +kernel
    unfold getDelegatedCodeAddress
    rw [ite_eq_right (fun valid => size valid.1)]
  obtain ⟨child,pre,out,rules,code,yes⟩ :=
    forwards_of_run fork LeanSphincsProfile.forwards pins.adapter plain pins.ordinary bound answer
  exact (lsf_of_answer (by rw [code]; exact pins.verifier)
    (by rw [rules]; exact pins.dependency) bound yes).2

/-- Interpret the model's verifier for this key and edit as the reference
algorithm. This is a specification of Env.verify on *all* signatures for
the statement, independent of which calls return successfully. -/
theorem adapter_lsf_sound {c : Codec} {m : Agile.State} {e : Agile.Env}
    {x : Invocation s b} {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (pins : LsfPins s x.after (keyProfile s b c k))
    (model : e.verify k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) =
      LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 (modelHash s c m g))) :
    AdapterSound c m e x k g := by
  intro sig bound yes
  rw [model]
  exact (adapter_lsf_verify fork pins bound yes).2

/-- Starting at PC zero of the owner, the actual retirement proof verifies
against the represented reusable key and the canonical digest. No model
verification or adapter behavior premise is needed for this implication. -/
theorem retirement_lsf {d : Devm} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) :
    ∃ x : Invocation s b, ∀ (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group),
      c.slot = mapSlot → RepAt c (words s b) m (actor s) (scheme k.key) →
      TargetEpoch c s b m → Agile.row m (actor s) = some (k,g) →
      Agile.kind (scheme k.key) = false → LsfPins s x.after (keyProfile s b c k) →
      (proofBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk
        (be 32 (keyMaterial k.key)) (be 32 (modelHash s c m g))
        ((proofBytes s).map UInt8.toNat) = true := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨x⟩ := invocation checks
  refine ⟨x,?_⟩
  intro c m k g hash rep target row kind pins
  apply adapter_lsf_verify fork pins _ (verifier_payload fork call hash x rep target row kind)
  rw [proofBytes,sliceD_length]
  exact x.bound

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.lsf_of_answer
#print axioms Blanc.Lift.FlatSafeOwner.adapter_lsf_verify
#print axioms Blanc.Lift.FlatSafeOwner.adapter_lsf_sound
#print axioms Blanc.Lift.FlatSafeOwner.retirement_lsf
