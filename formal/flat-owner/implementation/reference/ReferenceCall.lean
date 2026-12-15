import FlatV.ReferenceManager

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}

/-- The profile determines which reference function interprets this vote. -/
def ReferenceVote (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (k : Credential) (g : Local.Group) (idx : Nat) : Prop :=
  let p := evmProfile s b (Agile.ident (scheme k.key))
  if Agile.kind (scheme k.key) = false then
    Reference.Reusable s b e k (modelDigest s c m g) (statementFor s m g k.key idx)
  else
    (∀ u : Devm, u.getStor = b.getStor → ProfileMatches u p → D6Pins s u p) ∧
    e.verify k.key (statementFor s m g k.key idx) =
      d6Verify p.parameters (keyMaterial k.key) (modelDigest s c m g) idx (Edit.keyHeight k.key)

structure ReferenceContext (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) : Prop where
  hash : c.slot = mapSlot
  chain : c.chain = chainOf s
  row : ∃ v, RepAt c (words s b) m (signer s) v
  profile : ∀ k g, Agile.row m (signer s) = some (k,g) →
    RepAt c (words s b) m (signer s) (scheme k.key) ∧ Edit.Interprets s b e (scheme k.key)
  binding : ∀ k g, Agile.row m (signer s) = some (k,g) →
    ∀ idx, Index s (voter s b) idx → ReferenceVote s b c m e k g idx

theorem ReferenceContext.context (ctx : ReferenceContext s b c m e)
    (image : s.code = code) (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : Selector s) (run : Exec 0 s b (.ok d)) (bound : All.Bounded m) :
    Context s b c m e := by
  have height := bound.voter image fresh fork sel run ctx.hash ctx.chain ctx.row
  refine ⟨ctx.hash,ctx.chain,ctx.row,height,ctx.profile,?_⟩
  intro k g found idx rule
  obtain ⟨env,_,_,auth,_⟩ := signed image fresh fork sel run height
  obtain ⟨_,rep⟩ := ctx.row
  obtain ⟨a,r,actual,old,_⟩ := prior ctx.hash ctx.chain rep auth
  rw [found,Option.some.injEq,Prod.mk.injEq] at actual
  obtain ⟨rfl,rfl⟩ := actual
  have check := ctx.binding _ _ found idx rule
  unfold ReferenceVote at check
  dsimp only at check
  split at check
  · exact sound_lsf fork old (by assumption) rule check.pins check.model
  · exact sound_d6 fork old env height rule check.1 check.2

end Blanc.Lift.FlatSafeOwner.Sign

namespace Blanc.Lift.FlatSafeOwner.Reference
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure Conditions (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  bounded : All.Bounded m
  configure : cdw s 0 / 2^224 = Config.selector → Config.ReferenceContext s b d c m e reads
  edit : cdw s 0 / 2^224 = Edit.selector → Edit.ReferenceContext s b d c m e reads
  reset : cdw s 0 / 2^224 = Reset.selector → Reset.ReferenceContext s b c m e reads
  retire : cdw s 0 / 2^224 = retireSelector → All.ReferenceRetire s b d c m e reads
  approval : Sign.Selector s → Sign.ReferenceContext s b c m e

/-- Derive the implementation's verifier obligations from the two pinned
adapter/verifier pairs and the interpretation of the model on the checked
statements. The bytecode proof supplies the actual positive answers. -/
theorem sound (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (ctx : Conditions s b d c m e reads)
    (run : Exec 0 s b (.ok d)) : All.Sound s b d c m e reads := by
  refine ⟨⟨fun sel => (ctx.configure sel).context fork,fun sel => (ctx.edit sel).context fork,
    fun sel => (ctx.reset sel).context fork,fun sel => (ctx.retire sel).context fork,?_⟩,
    ctx.bounded⟩
  intro sel
  have sig := (ctx.approval sel).context image fresh fork sel run ctx.bounded
  exact ⟨sig.hash,sig.chain,sig.row,sig.profile,sig.sound⟩

theorem refines (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (ctx : Conditions s b d c m e reads)
    (run : Exec 0 s b (.ok d)) : All.Result s b d c m e reads :=
  All.refines image fresh fork (sound image fresh fork ctx run) run

end Blanc.Lift.FlatSafeOwner.Reference
