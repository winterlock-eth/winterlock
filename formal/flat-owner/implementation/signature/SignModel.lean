import FlatV.SignProof
import FlatV.SignPrior

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group} {idx : Nat}

/-- The last three ABI words distinguish a message from a transaction
and bind both the signed nonce and the transaction lane. -/
def purposeBytes : Purpose → List Nat
  | .msg => be 32 1 ++ be 32 0 ++ be 32 0
  | .tx n lane => be 32 0 ++ be 32 n ++ be 32 lane.val

def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) :=
  let q := query s g
  let body := Hk (be 32 (rowId (signer s)) ++ be 32 q.account.safe ++ be 32 q.hash ++ purposeBytes q.purpose)
  statementWord (domainWord s (c.plan m.ledger.current.base.era)) 6 (rowId (signer s))
    (c.stamp m.ledger (signer s) g) body

theorem digest_eq (env : Envelope s b) (old : Prior s b c m k g) :
    modelDigest s c m g = signedDigest s b := by
  have hn : nonce s < 2^256 := cdw_lt ..
  have hk := env.kind
  have stamp := old.stamp
  unfold voter at stamp
  simp only [modelDigest,signedDigest,approvalDigest,query,wallet,rowId_signer,old.plan,stamp,
    voteBytes,voteNonce,purpose]
  by_cases msg : kind s = 2
  · simp [msg,purposeBytes,toNat_toB256',List.append_assoc]
  have lt : kind s < 2 := by omega
  simp only [ite_eq_right msg,purposeBytes,toNat_toB256',Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt lt,List.append_assoc]

def statementFor (s : Sevm) (m : Agile.State) (g : Local.Group) (key : Key) (idx : Nat) :=
  let q := query s g
  let era := m.ledger.current.base.era
  match key with
  | .reusable .. => Agile.Statement.reusable (FlatSafeOwner.domain s) era (signer s).group g q.id q.gen q.account q.purpose q.hash
  | .wots .. => Agile.Statement.leaf (FlatSafeOwner.domain s) era (signer s).group g q.id q.gen q.account idx q.hash

/-- Only the interpretation of a positive response to this exact
approval and the observed profile is required from the verifier. -/
def SoundFor (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (k : Credential) (g : Local.Group) (idx : Nat) :=
  let p := evmProfile s b (Agile.ident (scheme k.key))
  ∀ (after : Devm) (sig : Bytes), after.getStor = b.getStor → ProfileMatches after p →
    sig.length ≤ 32768 →
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p (keyMaterial k.key) (modelDigest s c m g) idx (Edit.keyHeight k.key) sig)
      (toU8 (be 32 1)) →
    e.verify k.key (statementFor s m g k.key idx) (sig.map UInt8.toNat) = true

theorem model_check (hash : c.slot = mapSlot) (rep : RepAt c (words s b) m (signer s) (scheme k.key))
    (env : Envelope s b) (old : Prior s b c m k g) (answer : Accepted s b idx)
    (profile : Edit.Interprets s b e (scheme k.key)) (sound : SoundFor s b c m e k g idx) :
    Agile.checkKey e m.catalog k.key (statementFor s m g k.key idx) (query s g).sig = true := by
  dsimp only [Accepted] at answer
  rw [old.profile,old.material,old.height,← digest_eq env old] at answer
  obtain ⟨gate,after,same,matched,yes⟩ := answer
  refine Bool.and_eq_true_iff.mpr ⟨Edit.active_of_check hash rep profile gate same matched,
    sound after (signature s) same matched ?_ yes⟩
  rw [signature,sliceD_length]
  exact env.limit

end Blanc.Lift.FlatSafeOwner.Sign
