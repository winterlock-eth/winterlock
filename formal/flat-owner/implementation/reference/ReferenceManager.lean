import FlatV.ReferenceKey

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d u : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- `Context` with the issuer's verifier fixed to leanSPHINCS-f: the model's
signing oracle reads the configure order with its signed deadline as the
reference function on the model's configure digest. -/
structure ReferenceContext (s : Sevm) (b d : Devm) (i : Inspection s b (actor s)) (j : Inspection s d (survivor s))
    (u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  pre : Rep c reads (words s b) m
  sep : cdw s 228 ≠ 0 → Separated (targetId s)
  named : BuiltinNamed s
  frames : ∀ r v, reads r v → Frame s b c r v
  source : ∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)
  hint : ∀ k n, live c (words s d) (survivor s) = some (k,n) → reads (survivor s) (scheme k.key)
  cover : reads (actor s) (target s)
  envI : ProfileEnvironment c e.votes i
  envJ : ProfileEnvironment c e.votes j
  env : TargetEnvironment s u e.votes
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Reference.Reusable s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (keyMaterial k.key)
      (modelDigest s c m g) (e.signed k.key (.configure (domain s) (order s m g)) (configDeadline s))

theorem ReferenceContext.context {i : Inspection s b (actor s)} {j : Inspection s d (survivor s)}
    (ctx : ReferenceContext s b d i j u c m e reads) (fork : CoveredFork s.benvStat.fork) :
    Context s b d i j u c m e reads := by
  refine ⟨ctx.hash,ctx.genesis,ctx.pre,ctx.sep,ctx.named,ctx.frames,ctx.source,ctx.hint,ctx.cover,
    ctx.envI,ctx.envJ,ctx.env,ctx.history,?_⟩
  intro k g found kind sig yes
  exact (ctx.sound k g found kind).sound fork (Sign.CodeKept.refl b) yes

end Blanc.Lift.FlatSafeOwner.Config

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- `Context` with both checked keys fixed to leanSPHINCS-f on the entry state:
the issuer's profile for the release and the plan's profile for the acceptance,
each with its own signed deadline. -/
structure ReferenceContext (s : Sevm) (b u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  genesisHead : GenesisHead c
  heads : HeadCodec s c
  pre : Rep c reads (words s b) m
  sep : Separated s
  blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0
  frames : ∀ r v, reads r v → Frame s b c r v
  source : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)
  target : reads (actor s) (scheme (plan s).key)
  envRelease : ReleaseEnvironment s b c e.votes
  envAccept : AcceptEnvironment s u c e.votes
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Reference.Reusable s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (keyMaterial k.key)
      (modelDigest s c m g 0 (releaseDeadline s))
      (e.signed k.key (.reset .release (consent s m)) (releaseDeadline s)) ∧
    Reference.Reusable s b (cdw s 100) (profileOf c (words s b) (cdw s 100)) (cdw s 132)
      (modelDigest s c m g 1 (acceptDeadline s))
      (e.signed (plan s).key (.reset .accept (consent s m)) (acceptDeadline s))

/-- The acceptance check runs on `u`, which has the entry's storage and keeps the
pinned (nonempty) runtimes. -/
theorem ReferenceContext.context (ctx : ReferenceContext s b u c m e reads)
    (fork : CoveredFork s.benvStat.fork) (obs : Observed b u) : Context s b u c m e reads := by
  refine ⟨ctx.hash,ctx.genesis,ctx.genesisHead,ctx.heads,ctx.pre,ctx.sep,ctx.blank,ctx.frames,
    ctx.source,ctx.target,ctx.envRelease,ctx.envAccept,ctx.history,?_⟩
  intro k g found kind
  obtain ⟨release,accept⟩ := ctx.sound k g found kind
  have same : words s u = words s b := funext (sto_of_stor (congrFun obs.1) s.currentTarget)
  refine ⟨fun sig yes => release.sound fork (Sign.CodeKept.refl b) yes,fun sig yes => ?_⟩
  rw [same] at yes
  exact accept.sound fork obs.2 yes

end Blanc.Lift.FlatSafeOwner.Reset

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- `RetireContext` with the issuer's verifier fixed to leanSPHINCS-f: the model's
signing oracle reads the retirement with its signed deadline as the reference
function on the model's retirement digest. -/
structure ReferenceRetire (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  genesis : GenesisOf s b c
  target : TargetEpoch c s b m
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : InspectionContext s b c e.votes m reads (actor s)
  hint : InspectionContext s d c e.votes m reads (witness s)
  layout : ∀ k g, Agile.row m (actor s) = some (k,g) →
    ∀ r v, reads r v → Lookup s b c m g r v
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) →
    Reference.Reusable s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (keyMaterial k.key)
      (modelHash s c m g (deadlineOf s))
      (e.signed k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) (deadlineOf s))

theorem ReferenceRetire.context (ctx : ReferenceRetire s b d c m e reads)
    (fork : CoveredFork s.benvStat.fork) : RetireContext s b d c m e reads := by
  refine ⟨ctx.hash,ctx.genesis,ctx.target,ctx.pre,ctx.history,ctx.source,ctx.hint,ctx.layout,?_⟩
  intro k g found sig yes
  exact (ctx.sound k g found).sound fork (Sign.CodeKept.refl b) yes

end Blanc.Lift.FlatSafeOwner.All
