import FlatV.AbiPayload
import FlatV.VerifierProfile
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- The caller used the live registration, the configured target and the
canonical ABI payload. This statement needs no adapter soundness premise. -/
theorem invocation_encoding {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false) : Encoding c m x k g := by
  have key := invocation_key fork call hash x rep row kind
  have profile := invocation_profile (k := k) hash x key
  refine ⟨digest_law fork call hash x rep target row,?_,?_⟩
  · exact congrArg B256.toAdr profile.target
  obtain ⟨f,room⟩ := profile.free
  unfold Invocation.input invocationBytes
  dsimp only
  rw [key.key,key.height]
  exact payload_bytes (idx := 0) (height := 0) room x.bound profile.dep profile.params
    profile.fits (by decide) (by decide)

/-- The child message carries exactly these bytes to the configured
address and reports success with exactly one true word. -/
theorem verifier_payload {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false) :
    let p := keyProfile s b c k
    StaticAnswered s x.after (Nat.toB256 p.adapter).toAdr
      (adapterInput p (keyMaterial k.key) (modelHash s c m g) (proofBytes s)) (toU8 (be 32 1)) := by
  have enc := invocation_encoding fork call hash x rep target row kind
  have answer : StaticAnswered s x.after x.target x.input (toU8 (be 32 1)) := x.answer
  rw [enc.adapter,enc.bytes,enc.digest] at answer
  exact answer

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation_encoding
#print axioms Blanc.Lift.FlatSafeOwner.verifier_payload
