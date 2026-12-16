import FlatV.TraceAdvance
import FlatV.D6Counted

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {first : Reconcile.Plan} {reads : Agile.Row → Scheme → Prop}
  {k : Credential} {g : Local.Group}

private theorem tree_key (old : Prior s b c m k g) (positive : 0 < keyHeight k.key) :
    let r := voter s b
    k.key = .wots r.id r.material r.start r.height := by
  dsimp only
  cases h : k.key with
  | reusable _ _ => rw [h] at positive; contradiction
  | wots v root start height =>
    have same := (old.start v root start height h).1
    rw [old.profile,old.material,old.height,h,same]
    rfl

private theorem enrollment {E : Agile.Provenance.Evidence} (history : History E (FlatSafeOwner.domain s) first m)
    (old : Prior s b c m k g) (positive : 0 < keyHeight k.key)
    (found : Agile.row m (signer s) = some (k,g))
    (yes : Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true) :
    let r := voter s b
    let tree : Credential := ⟨.wots r.id r.material r.start r.height,payment (wallet s)⟩
    Agile.row m (signer s) = some (tree,g) ∧
    Enrolled E (FlatSafeOwner.domain s) first m.ledger.current.base.era (signer s) tree g := by
  have key := tree_key old positive
  have live : Agile.row m (signer s) = some (⟨.wots (voter s b).id (voter s b).material
      (voter s b).start (voter s b).height,k.rights⟩,g) := by
    dsimp only at key
    rw [found,← key]
  obtain ⟨prior,_,rights,_⟩ := tx_valid history yes live
  change k.rights = payment (wallet s) at rights
  dsimp only
  rw [← rights]
  exact ⟨live,prior⟩

/-- A successful call through the pinned pair gives a transaction scoped
to this wallet, a signed enrollment of the exact tree in the current era,
and a reference computation of its committed root. The nonce response
is evidence about the caller. Single use of secrets remains off-chain. -/
theorem tx_valid_d6 (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (before : Signed.Tracked s b first reads c m)
    (src : ∃ v, reads (signer s) v)
    (profiles : ∀ k g, Agile.row m (signer s) = some (k,g) → TreeProfile s b c m e k g) :
    let r := voter s b
    let idx := 2*(nonce s - r.start) + kind s
    let tree : Credential := ⟨.wots r.id r.material r.start r.height,payment (wallet s)⟩
    d.getStor = b.getStor ∧ d.output = magic s ∧
    asked s = safeTxHash (chainOf s) (account s)
      ((s.data.sliceD (pos s + 64) 288 0).map UInt8.toNat) (nonce s) ∧
    AcceptedLeaf s b idx ∧ nonce s + 1 < 2^256 ∧
    (∃ call, call.getStor = b.getStor ∧ NonceReply s call) ∧
    ∃ g, Agile.row m (signer s) = some (tree,g) ∧
      Enrolled (Signed.Receipt (FlatSafeOwner.domain s)) (FlatSafeOwner.domain s) first m.ledger.current.base.era (signer s) tree g ∧
      modelDigest s c m g = signedDigest s b ∧
      Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true ∧
      (profileWord (words s b) r.id).parameters = 0 ∧ 0 < r.height ∧ r.height ≤ 64 ∧ idx < 2^r.height ∧
      (signature s).length = 1240 + 24*r.height ∧
      ∃ root seed, root < 2^256 ∧ root ≠ 0 ∧ root % 2^64 = 0 ∧ seed < 2^128 ∧
        r.material = D6Profile.keyOf root seed ∧
        signature s = toU8 (be 32 root ++ be 32 seed) ++ (signature s).drop 64 ∧
        Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed idx
          (modelDigest s c m g) ((signature s).drop 64) = .word root := by
  obtain ⟨v,read⟩ := src
  have rep := before.rep _ v read
  obtain ⟨st,out,leaf,limit,reply,k,g,found,digest,yes,valid⟩ :=
    counted_d6 image fresh fork sel run hash chain genesis ⟨v,rep⟩
      (fun k g found => (All.keyHeight_sign k.key).trans_le (before.bounded _ k g found)) profiles
  obtain ⟨env,_,allowed,_⟩ := signed_path image fresh fork sel run
  obtain ⟨_,_,other,old,_⟩ := prior hash chain genesis env.row rep allowed
  rw [found] at other
  cases Option.some.inj other
  obtain ⟨live,issued⟩ := enrollment before.history old valid.2.1 found yes
  rw [← old.profile,← old.material,← old.height] at valid
  refine ⟨st,out,?_,leaf,limit,reply,g,live,issued,digest,yes,valid⟩
  have tx : kind s ≠ 2 := Nat.ne_of_lt leaf.tx
  simpa only [message,envelopeHash,decide_eq_true_eq,ite_eq_right tx] using env.digest

end Blanc.Lift.FlatSafeOwner.Sign
