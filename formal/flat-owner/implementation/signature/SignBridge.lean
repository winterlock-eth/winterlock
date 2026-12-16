import FlatV.SignModel

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group} {idx : Nat}

theorem counted (env : Envelope s b) (old : Prior s b c m k g)
    (found : Agile.row m (signer s) = some (k,g))
    (allowed : permits k.rights (query s g) = true) (rule : Index s (voter s b) idx)
    (yes : Agile.checkKey e m.catalog k.key (statementFor s m g k.key idx) (query s g).sig = true) :
    Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true := by
  have epoch := Local.registration_epoch found
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [Agile.matchesDemand,demand,request,query,wallet,FlatSafeOwner.domain],?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true rfl,?_⟩
  unfold Agile.row at found
  simp only [Local.accepts,request,show (query s g).id = (signer s).id from rfl,found,allowed,
    Bool.and_true]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨rfl,trivial,epoch,rfl⟩,?_⟩
  have height := old.height
  cases key : k.key with
  | reusable v pk =>
    rw [key] at yes
    exact yes
  | wots v root start h =>
    obtain ⟨hs,nz⟩ := old.start v root start h key
    rw [key,keyHeight] at height
    rcases rule with ⟨zero,_⟩ | ⟨_,tx,lo,hi,eq⟩
    · exact (nz (height.symm.trans zero)).elim
    rw [hs] at lo hi eq
    rw [height] at hi
    have hk := env.kind
    have narrow : kind s < 2 := by omega
    rw [key] at yes
    simp only [Flat.check,query,purpose,ite_eq_right tx,Nat.mod_eq_of_lt narrow]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ⟨lo,hi⟩,?_⟩
    rw [Nat.mul_comm _ 2,← eq]
    exact yes

structure Context (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env) : Prop where
  hash : c.slot = mapSlot
  chain : c.chain = chainOf s
  genesis : GenesisOf s b c
  row : ∃ v, RepAt c (words s b) m (signer s) v
  height : (voter s b).height ≤ 64
  profile : ∀ k g, Agile.row m (signer s) = some (k,g) →
    RepAt c (words s b) m (signer s) (scheme k.key) ∧ Interprets s b c e (scheme k.key)
  sound : ∀ k g, Agile.row m (signer s) = some (k,g) →
    ∀ idx, Index s (voter s b) idx → SoundFor s b c m e k g idx

/-- Both successful ABI entry points yield an approval counted by the
owner model. Account-specific policy stays outside the owner's decision. -/
theorem signed_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (ctx : Context s b c m e) :
    Envelope s b ∧ d.getStor = b.getStor ∧ d.output = magic s ∧
      ∃ k g, Agile.row m (signer s) = some (k,g) ∧
        modelDigest s c m g = signedDigest s b ∧
        Agile.base e (FlatSafeOwner.domain s) m (demand s) (request s m g) = true := by
  obtain ⟨env,st,magic,auth,idx,_,rule,ans⟩ := signed image fresh fork sel run ctx.height
  obtain ⟨_,rep⟩ := ctx.row
  obtain ⟨k,g,found,old,allowed⟩ := prior ctx.hash ctx.chain ctx.genesis env.row rep auth
  obtain ⟨src,profile⟩ := ctx.profile k g found
  have yes := model_check fork ctx.hash ctx.genesis src env old ans profile (ctx.sound k g found idx rule)
  exact ⟨env,st,magic,k,g,found,digest_eq env old,counted env old found allowed rule yes⟩

end Blanc.Lift.FlatSafeOwner.Sign
