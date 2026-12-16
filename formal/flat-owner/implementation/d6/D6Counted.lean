import FlatV.D6Model
import FlatV.SignBridge

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}

/-- The D6 runtimes are pinned on the entry state (the built-in verifier, or the configured
profile's adapter and dependency). The model interprets this credential and statement by the
reference computation. -/
structure TreeProfile (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (k : Credential) (g : Local.Group) : Prop where
  rep : RepAt c (words s b) m (signer s) (scheme k.key)
  interprets : Interprets s b c e (scheme k.key)
  pins : D6Pinned s b (Agile.ident (scheme k.key)) (profileWord (words s b) (Agile.ident (scheme k.key)))
  model : ∀ idx, Index s (voter s b) idx →
    e.verify k.key (statementFor s m g k.key idx) =
      d6Verify (profileWord (words s b) (Agile.ident (scheme k.key))).parameters
        (keyMaterial k.key) (modelDigest s c m g) idx (keyHeight k.key)

/-- A counted Safe transaction and an independently checked root for
the same credential, approval digest, proof and nonce-selected leaf. -/
theorem counted_d6 (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (src : ∃ v, RepAt c (words s b) m (signer s) v)
    (bounded : ∀ k g, Agile.row m (signer s) = some (k,g) → keyHeight k.key ≤ 64)
    (profiles : ∀ k g, Agile.row m (signer s) = some (k,g) → TreeProfile s b c m e k g) :
    let r := voter s b
    let idx := 2*(nonce s - r.start) + kind s
    d.getStor = b.getStor ∧ d.output = magic s ∧ AcceptedLeaf s b idx ∧
    nonce s + 1 < 2^256 ∧ (∃ call, call.getStor = b.getStor ∧ NonceReply s call) ∧
    ∃ k g, Agile.row m (signer s) = some (k,g) ∧
      modelDigest s c m g = signedDigest s b ∧
      Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true ∧
      D6Valid (profileWord (words s b) (Agile.ident (scheme k.key))) (keyMaterial k.key)
        (modelDigest s c m g) idx (keyHeight k.key) (signature s) := by
  obtain ⟨_,rep⟩ := src
  obtain ⟨env,_,auth,_⟩ := signed_path image fresh fork sel run
  obtain ⟨k,g,found,old,allowed⟩ := prior hash chain genesis env.row rep auth
  have height : (voter s b).height ≤ 64 := old.height.trans_le (bounded k g found)
  obtain ⟨_,st,magic,_,idx,_,rule,ans⟩ := signed image fresh fork sel run height
  have tree := profiles k g found
  have sound := sound_d6 fork old env height rule tree.pins (tree.model idx rule)
  have yes := model_check hash genesis tree.rep env old ans tree.interprets sound
  obtain ⟨⟨a,same,kept,valid⟩,leaf,limit,check⟩ := signed_d6_pinned image fresh fork sel height run
    (by rw [old.profile]; exact tree.pins)
  obtain ⟨hrow,dig⟩ := voter_keep genesis same kept
  rw [hrow, dig, old.profile, old.material, old.height, ← digest_eq env old] at valid
  exact ⟨st,magic,leaf,limit,check,k,g,found,digest_eq env old,counted env old found allowed rule yes,valid⟩

end Blanc.Lift.FlatSafeOwner.Sign
