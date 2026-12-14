import FlatV.D6Model
import FlatV.AllHeight
import FlatV.SignBridge

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}

/-- The verifier identity is checked in the answering world. The model
interprets this credential and statement by the reference computation. -/
structure TreeProfile (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (k : Credential) (g : Local.Group) : Prop where
  rep : RepAt c (words s b) m (signer s) (scheme k.key)
  interprets : Edit.Interprets s b e (scheme k.key)
  pins : ∀ (u : Devm), u.getStor = b.getStor →
    ProfileMatches u (evmProfile s b (Agile.ident (scheme k.key))) →
    D6Pins s u (evmProfile s b (Agile.ident (scheme k.key)))
  model : ∀ idx, Index s (voter s b) idx →
    e.verify k.key (statementFor s m g k.key idx) =
      d6Verify (evmProfile s b (Agile.ident (scheme k.key))).parameters
        (keyMaterial k.key) (modelDigest s c m g) idx (Edit.keyHeight k.key)

/-- A counted Safe transaction and an independently checked root for
the same credential, approval digest, proof and nonce-selected leaf. -/
theorem counted_d6 (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (src : ∃ v, RepAt c (words s b) m (signer s) v) (bounded : All.Bounded m)
    (profiles : ∀ k g, Agile.row m (signer s) = some (k,g) → TreeProfile s b c m e k g) :
    let r := voter s b
    let idx := 2*(nonce s - r.start) + kind s
    d.getStor = b.getStor ∧ d.output = magic s ∧ AcceptedLeaf s b idx ∧
    nonce s + 1 < 2^256 ∧ (∃ call, call.getStor = b.getStor ∧ NonceReply s call) ∧
    ∃ k g, Agile.row m (signer s) = some (k,g) ∧
      modelDigest s c m g = signedDigest s b ∧
      Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true ∧
      D6Valid (evmProfile s b (Agile.ident (scheme k.key))) (keyMaterial k.key)
        (modelDigest s c m g) idx (Edit.keyHeight k.key) (signature s) := by
  have height := bounded.voter image fresh fork sel run hash chain src
  obtain ⟨env,st,magic,auth,idx,_,rule,ans⟩ := signed image fresh fork sel run height
  obtain ⟨_,rep⟩ := src
  obtain ⟨k,g,found,old,allowed⟩ := prior hash chain rep auth
  have tree := profiles k g found
  have sound := sound_d6 fork old env height rule tree.pins (tree.model idx rule)
  have yes := model_check hash tree.rep env old ans tree.interprets sound
  obtain ⟨valid,leaf,limit,check⟩ := signed_d6_pinned image fresh fork sel height run (by
    simp only [old.profile]
    exact fun _ u same checked _ => tree.pins u same checked)
  rw [old.profile,old.material,old.height,← digest_eq env old] at valid
  exact ⟨st,magic,leaf,limit,check,k,g,found,digest_eq env old,counted env old found allowed rule yes,valid⟩

end Blanc.Lift.FlatSafeOwner.Sign
