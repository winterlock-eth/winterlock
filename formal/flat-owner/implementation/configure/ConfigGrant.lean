import FlatV.ConfigModel

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {k : Credential} {g : Local.Group}

/-- Interpretation of the issuer's verifier (external): a signature that the
verifier of the credential's profile accepts for its key material and the model's
configure digest signs the model's configure statement with the call's deadline. -/
def VerifierSound (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (k : Credential) (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k)
    (Nat.toB256 (keyMaterial k.key)) (Nat.toB256 (modelDigest s c m g)) (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed k.key (.configure (domain s) (order s m g)) (configDeadline s) (sig.map UInt8.toNat) = true

/-- The order signs the registered issuer stamp and the profile ID under the
active plan, the exact switch requested in calldata and the signed deadline. -/
theorem grant (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (data : s.data.length < 2^256)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false)
    (sound : VerifierSound s b c m e k g) :
    modelDigest s c m g = configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) ∧
      e.signed k.key (.configure (domain s) (order s m g)) (configDeadline s)
        ((configProof s).map UInt8.toNat) = true := by
  obtain ⟨x⟩ := invocation auth
  exact ⟨(digest_law hash genesis auth.signer auth.flag rep row).symm,
    sound _ (verifier_payload fork auth hash genesis x rep row kind (auth.span data))⟩

end Blanc.Lift.FlatSafeOwner.Config
