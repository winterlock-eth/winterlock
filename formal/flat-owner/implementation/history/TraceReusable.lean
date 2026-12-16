import FlatV.TraceAdvance
import FlatV.SignReport

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {first : Reconcile.Plan} {reads : Agile.Row → Scheme → Prop}

/-- At height zero the ABI always selects index zero. Interpret only
that approval, in the actual profile that answered the owner: the voter's
profile is leanSphincs-f (`LsfPinned`, kept by the vote's static calls). -/
theorem valid_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (before : Signed.Tracked s b first reads c m)
    (src : ∃ v, reads (signer s) v)
    (height : (voter s b).height = 0)
    (pins : LsfPinned s b (voter s b).id (profileWord (words s b) (voter s b).id))
    (profiles : ∀ k g, Agile.row m (signer s) = some (k,g) →
      reads (signer s) (scheme k.key) ∧ Interprets s b c e (scheme k.key) ∧
      e.verify k.key (statementFor s m g k.key 0) =
        LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 (modelDigest s c m g))) :
    d.getStor = b.getStor ∧ d.output = magic s ∧ Envelope s b ∧
    ∃ k g, Agile.row m (signer s) = some (k,g) ∧
      k.key = .reusable (voter s b).id (voter s b).material ∧
      Origin (Signed.Receipt (FlatSafeOwner.domain s)) (FlatSafeOwner.domain s)
        first m.ledger.current.base.era (signer s) k g ∧
      modelDigest s c m g = signedDigest s b ∧
      Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true ∧
      Signed.Verified k.key (modelDigest s c m g) (query s g).sig := by
  obtain ⟨env,st,magic,auth,idx,_,rule,ans⟩ := signed image fresh fork sel run (by omega)
  have zero := (rule.resolve_right (fun tree => tree.1 height)).2.2
  subst idx
  obtain ⟨v,read⟩ := src
  obtain ⟨k,g,found,old,allowed⟩ := prior hash chain genesis env.row (before.rep _ _ read) auth
  obtain ⟨cover,profile,model⟩ := profiles k g found
  have key : k.key = .reusable (voter s b).id (voter s b).material := by
    rw [old.profile,old.material]
    cases h : k.key with
    | reusable => rfl
    | wots v root start depth =>
      have nz := (old.start v root start depth h).2
      rw [old.height,h] at height
      exact (nz height).elim
  have reusable : Agile.kind (scheme k.key) = false := by rw [key]; rfl
  have pinsK : LsfPinned s b (Agile.ident (scheme k.key)) (profileWord (words s b) (Agile.ident (scheme k.key))) := by
    rw [← old.profile]
    exact pins
  have sound : SoundFor s b c m e k g 0 := sound_lsf fork old reusable rule pinsK model
  have yes := model_check hash genesis (before.rep _ _ cover) env old ans profile sound
  obtain ⟨a,same,kept,_,good⟩ := signed_lsf image fresh fork sel height run
  obtain ⟨hrow,dig⟩ := voter_keep genesis same kept
  have stor : sto a s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  simp only [hrow,dig,stor] at good
  obtain ⟨len,verify⟩ := good (pins.keep kept)
  refine ⟨st,magic,env,k,g,found,key,keys_valid before.history found,digest_eq env old,
    counted env old found allowed rule yes,?_,?_⟩
  · exact (List.length_map _).trans len
  rw [digest_eq env old,← old.material]
  exact verify

end Blanc.Lift.FlatSafeOwner.Sign
