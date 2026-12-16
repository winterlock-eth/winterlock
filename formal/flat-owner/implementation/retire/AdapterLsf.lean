import FlatV.PackedProof
import FlatV.RetireReceipt
import LsfEvm.Main
import Jaune.KeccakSpec

/-!
Reusable management with leanSphincs-f, through the built-in profile 1 (the owner
calls the pinned verifier directly) or through a configured profile whose adapter
forwards to the verifier. The verifier is the exact verified runtime.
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

/-- Two different byte strings with the same Keccak-256 hash. -/
def KeccakCollision (x y : ByteArray) : Prop :=
  x ≠ y ∧ ByteArray.keccak 0 x.size x = ByteArray.keccak 0 y.size y

theorem lsf_image_keccak : Bytes.keccak LeanSphincsFVerifier.code.data.toList =
    0x60a94c675161265d45f3343d1dc0f9eae885633695bbbb2d7c27efc2a26a8579 := by
  decide +kernel

/-- Built-in profile 1 pins the Keccak-256 hash of the verified leanSphincs-f
runtime. The kernel computes the hash of the 1,284 bytes. -/
theorem lsf_pinned : ByteArray.keccak 0 LeanSphincsFVerifier.code.size LeanSphincsFVerifier.code =
    Nat.toB256 (builtinProfile 1).dependencyRuntime := by
  rw [ByteArray.keccak_eq_fips_of_le 0 _ _ (by omega), List.drop_zero,
    List.take_of_length_le (l := LeanSphincsFVerifier.code.data.toList) (i := LeanSphincsFVerifier.code.size)
      (Nat.le_of_eq (Array.length_toList (xs := LeanSphincsFVerifier.code.data))),
    ← Bytes.keccak_eq_fips, lsf_image_keccak]
  rfl

/-- The verifier address of built-in profile 1. -/
def lsfDependency : Adr := (Nat.toB256 (builtinProfile 1).dependency).toAdr

theorem lsf_not_precompile {fork : Fork} (covered : CoveredFork fork) :
    ¬ (Fork.ruleSet fork).isPrecomp lsfDependency :=
  covered.cases (motive := fun f => ¬ (Fork.ruleSet f).isPrecomp lsfDependency)
    (by decide) (by decide) (by decide) (by decide)

theorem lsf_ordinary (fork : CoveredFork s.benvStat.fork) :
    s.benvStat.rules.isPrecomp lsfDependency = false :=
  propext (iff_of_false (lsf_not_precompile fork) (by decide))

/-- When `_verify` took built-in profile 1, the code at the pinned address is the
verified runtime, or it is a different byte string with the same Keccak-256 hash. -/
theorem VerifyAt.lsf_code {m : Mem} {y digest idx : Nat} {ptr len : B256}
    (x : VerifyAt s b m y digest idx ptr len) (one : builtinCode (keyId m y) = 1) :
    x.after.getCode lsfDependency = LeanSphincsFVerifier.code ∨
      KeccakCollision (x.after.getCode lsfDependency) LeanSphincsFVerifier.code := by
  rcases x.call with ⟨_,asked⟩ | ⟨zero,_⟩
  · have h := hash_of_extHash asked.hash (pinned_ne_zero _)
    rw [one] at h
    by_cases e : x.after.getCode lsfDependency = LeanSphincsFVerifier.code
    · exact Or.inl e
    · exact Or.inr ⟨e, h.trans lsf_pinned.symm⟩
  · rw [one] at zero
    exact absurd zero (by decide)

/-- Built-in profile 1: an accepted signature verifies, provided the pinned
address holds the verified runtime. -/
theorem builtin_lsf_verify {a : Devm} {key digest : Nat} {idx height : B256} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (code : a.getCode lsfDependency = LeanSphincsFVerifier.code)
    (acc : BuiltinAccepts s a 1 (Nat.toB256 key) (Nat.toB256 digest) idx height sig) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  unfold BuiltinAccepts at acc
  simp only [↓reduceIte] at acc
  obtain ⟨_,_,len,out,answer,_⟩ := acc
  unfold lsfBytes at answer
  rw [toBytes_toB256,toBytes_toB256,← List.append_assoc] at answer
  exact (lsf_of_answer code (lsf_ordinary fork) (by omega) answer).2

/-- A configured profile with leanSphincs-f pins: an accepted signature verifies. -/
theorem configured_lsf_verify {a : Devm} {p : Profile} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (pins : LsfPins s a p) (bound : sig.length ≤ 32768)
    (answer : StaticAnswered s a (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p (Nat.toB256 key).toNat (Nat.toB256 digest).toNat (Nat.toB256 0).toNat
        (Nat.toB256 0).toNat sig) (toU8 (be 32 1))) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  simp only [toNat_toB256',Nat.zero_mod] at answer
  have h := adapter_lsf_verify fork pins bound answer
  have w : (2:Nat)^256 = 256^32 := by norm_num
  rw [w,be_mod,be_mod] at h
  exact h

/-- The issuer's verifier is leanSphincs-f: built-in profile 1 with the verified
runtime at its pinned address, or a configured profile with `LsfPins`. -/
def LsfRoute (s : Sevm) (b : Devm) (c : Codec) (k : Credential) : Prop :=
  (builtinCode (Agile.ident (scheme k.key)) = 1 ∧ b.getCode lsfDependency = LeanSphincsFVerifier.code) ∨
    (builtinCode (Agile.ident (scheme k.key)) = 0 ∧ LsfPins s b (keyProfile s b c k))

theorem accepts_lsf {c : Codec} {k : Credential} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (route : LsfRoute s b c k)
    (acc : Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 key)
      (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  rcases acc with ⟨nz,acc⟩ | ⟨zero,bound,answer⟩ <;> rcases route with ⟨one,code⟩ | ⟨zero',pins⟩
  · rw [one] at acc
    exact builtin_lsf_verify fork code acc
  · exact absurd zero' nz
  · rw [one] at zero
    exact absurd zero (by decide)
  · exact configured_lsf_verify fork pins bound answer

/-- Interpret the model's signing oracle for this key and statement as the
reference algorithm. This specifies `Env.signed` on *all* signatures for the
statement, independent of which calls return successfully. -/
theorem adapter_lsf_sound {c : Codec} {m : Agile.State} {e : Deadline.Env}
    {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (route : LsfRoute s b c k)
    (model : ∀ sig, e.signed k.key (.edit (domain s) m.ledger.current.base.era (request s m g))
      (deadlineOf s) sig =
      LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 (modelHash s c m g (deadlineOf s))) sig) :
    VerifierSound s b c m e k g := by
  intro sig yes
  rw [model]
  exact (accepts_lsf fork route yes).2

/-- Starting at PC zero of the owner, the actual retirement proof verifies against
the represented reusable key and the model's retirement digest with the signed
deadline, when the issuer's verifier is leanSphincs-f. With built-in profile 1 no
code premise is needed: the code at the pinned address is the verified runtime or
collides with it under Keccak-256. No model verification or adapter behavior
premise is needed for this implication. Calldata shorter than `2^256` bytes keeps
the proof slice from wrapping (`proofSlice_span`). -/
theorem retirement_lsf {d : Devm} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key)) (target : TargetEpoch c s b m)
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false)
    (lsf : builtinCode (Agile.ident (scheme k.key)) = 1 ∨
      (builtinCode (Agile.ident (scheme k.key)) = 0 ∧ LsfPins s b (keyProfile s b c k))) :
    ((proofBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key))
        (be 32 (modelHash s c m g (deadlineOf s))) ((proofBytes s).map UInt8.toNat) = true) ∨
      KeccakCollision (b.getCode lsfDependency) LeanSphincsFVerifier.code := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨x⟩ := invocation checks
  have acc := verifier_payload fork call hash genesis x rep target row kind (checks.span data)
  rcases lsf with one | ⟨zero,pins⟩
  · obtain ⟨v⟩ := x.verified
    obtain ⟨hid,_,_⟩ := invocation_key call hash genesis x rep row kind
    have same := getCode_of_state (v.state.trans x.same) lsfDependency
    rcases v.lsf_code (by rw [hid]; exact one) with code | clash
    · exact Or.inl (accepts_lsf fork (Or.inl ⟨one,same ▸ code⟩) acc)
    · exact Or.inr (same ▸ clash)
  · exact Or.inl (accepts_lsf fork (Or.inr ⟨zero,pins⟩) acc)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.lsf_of_answer
#print axioms Blanc.Lift.FlatSafeOwner.adapter_lsf_verify
#print axioms Blanc.Lift.FlatSafeOwner.lsf_pinned
#print axioms Blanc.Lift.FlatSafeOwner.adapter_lsf_sound
#print axioms Blanc.Lift.FlatSafeOwner.retirement_lsf
