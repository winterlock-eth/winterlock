import FlatV.ReferenceKey

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure ReferenceChecks (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : InspectionContext s b c e m reads (actor s)
  hint : InspectionContext s d c e (next s m) reads (survivor s)
  cover : reads (actor s) (target s)
  env : TargetEnvironment s b e
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Reference.Reusable s b e k (modelDigest s c m g) (.configure (domain s) (order s m g))

structure ReferenceContext (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) extends ReferenceChecks s b d c m e reads where
  sep : cdw s 228 ≠ 0 → Separated (targetId s)
  frames : ∀ r v, reads r v → Frame s b c r v

theorem ReferenceContext.context (ctx : ReferenceContext s b d c m e reads)
    (fork : CoveredFork s.benvStat.fork) : Context s b d c m e reads := by
  refine ⟨⟨ctx.hash,ctx.pre,ctx.history,ctx.source,ctx.hint,ctx.cover,ctx.env,?_⟩,
    ctx.sep,ctx.frames⟩
  intro k g found reuse
  exact (ctx.toReferenceChecks.sound k g found reuse).sound fork reuse

end Blanc.Lift.FlatSafeOwner.Config

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure ReferenceChecks (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  head : c.head = Edit.historyHead
  pre : Rep c reads (words s b) m
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  source : ∀ k g, Agile.row m (actor s) = some (k,g) →
    reads (actor s) (scheme k.key) ∧ Edit.Interprets s b e (scheme k.key)
  target : reads (actor s) (scheme (plan s).key)
  env : Edit.Interprets s b e (scheme (plan s).key)
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Reference.Reusable s b e k (modelDigest s c m g 0) (.reset .release (consent s m)) ∧
    Reference.Reusable s b e (managerKey s) (modelDigest s c m g 1) (.reset .accept (consent s m))

structure ReferenceContext (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) extends ReferenceChecks s b c m e reads where
  sep : Separated s
  blank : ∀ i, i < 2 → words s b (rootHead s+i) = 0
  frames : ∀ r v, reads r v → Frame s b c r v

theorem ReferenceContext.context (ctx : ReferenceContext s b c m e reads)
    (fork : CoveredFork s.benvStat.fork) : Context s b c m e reads := by
  refine ⟨⟨ctx.hash,ctx.head,ctx.pre,ctx.history,ctx.source,ctx.target,ctx.env,?_⟩,
    ctx.sep,ctx.blank,ctx.frames⟩
  intro k g found reuse
  obtain ⟨release,accept⟩ := ctx.toReferenceChecks.sound k g found reuse
  exact ⟨release.sound fork reuse,accept.sound fork rfl⟩

end Blanc.Lift.FlatSafeOwner.Reset

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure ReferenceChecks (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (k : Credential) (g : Local.Group) : Prop where
  issuer : Interprets s b e (scheme k.key)
  grant : Agile.kind (scheme k.key) = false → Reference.Reusable s b e k (modelDigest s c m g (replacement s d) 0)
    (.edit (domain s) m.ledger.current.base.era (changeRequest s d m g))
  proposed : keyWord s 68 0 ≠ 0 → Interprets s b e (scheme (installed s d).key)
  accept : keyWord s 68 0 ≠ 0 → Agile.kind (scheme (installed s d).key) = false →
    Reference.Reusable s b e (installed s d) (modelDigest s c m g (replacement s d) 1)
      (.possession (domain s) m.ledger.current.base.era (changeRequest s d m g))

structure ReferenceContext (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  chain : c.chain = chainOf s
  head : c.head = historyHead
  era : words s b 0 % 2^64 ≠ 0
  unique : BlankUnique s
  sep : Separated s b
  frames : ∀ r v, reads r v → Frame s b c r v
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : ∃ v, reads (actor s) v
  dest : ∃ v, reads (target s) v
  hint : ∃ v, reads (survivor s) v
  issuer : ∀ a h, Agile.row m (actor s) = some (a,h) → reads (actor s) (scheme a.key)
  proposed : keyWord s 68 0 ≠ 0 → reads (target s) (scheme (installed s d).key)
  other : survivor s ≠ target s → ∀ a h, Agile.row m (survivor s) = some (a,h) →
    reads (survivor s) (scheme a.key)
  stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0
  checks : ∀ a h, Agile.row m (actor s) = some (a,h) → ReferenceChecks s b d c m e a h
  environment : ∀ i : Inspection s d (survivor s), ProfileEnvironment c e i

theorem ReferenceContext.context (ctx : ReferenceContext s b d c m e reads)
    (fork : CoveredFork s.benvStat.fork) : Context s b d c m e reads := by
  refine ⟨ctx.hash,ctx.chain,ctx.head,ctx.era,ctx.unique,ctx.sep,ctx.frames,ctx.pre,
    ctx.history,ctx.source,ctx.dest,ctx.hint,ctx.issuer,ctx.proposed,ctx.other,ctx.stamps,?_,
    ctx.environment⟩
  intro k g found
  have check := ctx.checks k g found
  exact ⟨check.issuer,fun reuse => (check.grant reuse).sound fork reuse,check.proposed,
    fun nz reuse => (check.accept nz reuse).sound fork reuse⟩

end Blanc.Lift.FlatSafeOwner.Edit

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure ReferenceRetire (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  target : TargetEpoch c s b m
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : Config.InspectionContext s b c e m reads (actor s)
  hint : Config.InspectionContext s d c e m reads (witness s)
  layout : ∀ k g, Agile.row m (actor s) = some (k,g) →
    ∀ r v, reads r v → Lookup s b c m g r v
  sound : ∀ (x : Invocation s b) k g, Agile.row m (actor s) = some (k,g) →
    ProfileMatches x.after (keyProfile s b c k) → LsfPins s x.after (keyProfile s b c k) ∧
      e.verify k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) =
        LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 (modelHash s c m g))

theorem ReferenceRetire.context (ctx : ReferenceRetire s b d c m e reads)
    (fork : CoveredFork s.benvStat.fork) : RetireContext s b d c m e reads := by
  refine ⟨ctx.hash,ctx.target,ctx.pre,ctx.history,ctx.source,ctx.hint,ctx.layout,?_⟩
  intro x k g found checked
  obtain ⟨pins,model⟩ := ctx.sound x k g found checked
  exact adapter_lsf_sound fork pins model

end Blanc.Lift.FlatSafeOwner.All
