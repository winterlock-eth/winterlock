import FlatV.ConfigGrant
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm}

/-- Starting at PC zero of the owner, the configure proof verifies against the
issuer's represented reusable key and the model's configure digest, when the
issuer's verifier is leanSphincs-f (as `retirement_lsf`). The verifier used here
belongs to the current manager; it can differ from the profile being configured. -/
theorem configure_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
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
