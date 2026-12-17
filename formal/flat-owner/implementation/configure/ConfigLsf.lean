import FlatV.ConfigGrant
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm}

/-- A raw acceptance with leanSphincs-f behind the ID (built-in code 1 with the
pinned runtime at its dependency, or a configured profile with `LsfPins`) is the
reference verification. -/
private theorem raw_lsf {a : Devm} {id : Nat} {p : Profile} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork)
    (route : (builtinCode id = 1 ∧ a.getCode lsfDependency = LeanSphincsFVerifier.code) ∨
      (builtinCode id = 0 ∧ LsfPins s a p))
    (acc : Accepts s a id p (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  rcases acc with ⟨nz,acc⟩ | ⟨zero,bound,answer⟩ <;> rcases route with ⟨one,code⟩ | ⟨zero',pins⟩
  · rw [one] at acc
    exact builtin_lsf_verify fork code acc
  · exact absurd zero' nz
  · rw [one] at zero
    exact absurd zero (by decide)
  · exact configured_lsf_verify fork pins bound answer

/-- Starting at PC zero of the owner, with no model: when the issuer's stored row
(`rowAt(signer)` at entry) has height zero and its profile is leanSphincs-f, the
configure proof is a 4,660-byte leanSphincs-f signature on the issuer's stored key
material and the compiled configure digest (with the signed deadline), or the code at
the built-in verifier's address collides with the proved runtime under Keccak-256. The
verifier used here belongs to the current manager; it can differ from the profile
being configured. -/
theorem configure_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (height : (rowView s b (cdw s 4)).height = 0)
    (lsf : builtinCode (rowView s b (cdw s 4)).id = 1 ∨
      (builtinCode (rowView s b (cdw s 4)).id = 0 ∧
        LsfPins s b (profileWord (words s b) (rowView s b (cdw s 4)).id))) :
    ((configProof s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (rowView s b (cdw s 4)).material)
        (be 32 (configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s)))
        ((configProof s).map UInt8.toNat) = true) ∨
      KeccakCollision (b.getCode lsfDependency) LeanSphincsFVerifier.code := by
  obtain ⟨auth,_,_⟩ := configure image fresh fork sel run
  obtain ⟨x⟩ := invocation auth
  obtain ⟨v⟩ := x.verified
  obtain ⟨_,_,at_⟩ := x.key
  have hid : keyId x.memory x.ptr = (rowView s b (cdw s 4)).id := by
    unfold keyId
    rw [at_.id,toNat_toB256',Nat.mod_eq_of_lt (rowView_id_lt s b _)]
  have hh : mword x.memory (x.ptr+128) = Nat.toB256 0 := by rw [at_.height,height]
  have acc := (v.accepts fork (by decide) (by rw [hh,toNat_toB256']; decide) (auth.span data)).state
    (v.state.trans x.same)
  rw [hid,at_.material,hh,sto_state x.same] at acc
  rcases lsf with one | ⟨zero,pins⟩
  · have same := getCode_of_state (v.state.trans x.same) lsfDependency
    rcases v.lsf_code (by rw [hid]; exact one) with code | clash
    · exact Or.inl (raw_lsf fork (Or.inl ⟨one,same ▸ code⟩) acc)
    · exact Or.inr (same ▸ clash)
  · exact Or.inl (raw_lsf fork (Or.inr ⟨zero,pins⟩) acc)

/-- The same in model terms: the configure proof verifies against the issuer's
represented reusable key and the model's configure digest, when the issuer's
verifier is leanSphincs-f (as `retirement_lsf`). -/
theorem configure_lsf_model (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false)
    (lsf : builtinCode (Agile.ident (scheme k.key)) = 1 ∨
      (builtinCode (Agile.ident (scheme k.key)) = 0 ∧ LsfPins s b (keyProfile s b c k))) :
    ((configProof s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key))
        (be 32 (modelDigest s c m g)) ((configProof s).map UInt8.toNat) = true) ∨
      KeccakCollision (b.getCode lsfDependency) LeanSphincsFVerifier.code := by
  obtain ⟨auth,_,_⟩ := configure image fresh fork sel run
  obtain ⟨x⟩ := invocation auth
  have acc := verifier_payload fork auth hash genesis x rep row kind (auth.span data)
  rcases lsf with one | ⟨zero,pins⟩
  · obtain ⟨v⟩ := x.verified
    obtain ⟨hid,_,_⟩ := invocation_key auth hash genesis x rep row kind
    have same := getCode_of_state (v.state.trans x.same) lsfDependency
    rcases v.lsf_code (by rw [hid]; exact one) with code | clash
    · exact Or.inl (accepts_lsf fork (Or.inl ⟨one,same ▸ code⟩) acc)
    · exact Or.inr (same ▸ clash)
  · exact Or.inl (accepts_lsf fork (Or.inr ⟨zero,pins⟩) acc)

end Blanc.Lift.FlatSafeOwner.Config
