import FlatV.RetireBridge

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- The model must cover the row being inspected and its registered
scheme, whether the call changes that scheme or a different one. The
profile environment is required for every inspection of the row (all of
them share the inspected state, `Inspection.same`). -/
structure InspectionContext (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env) (m : Agile.State)
    (reads : Agile.Row → Scheme → Prop) (r : Agile.Row) : Prop where
  row : ∃ v, reads r v
  profile : ∀ k h, Agile.row m r = some (k,h) → reads r (scheme k.key)
  environment : ∀ i : Inspection s b r, ProfileEnvironment c e i

/-- Both row coverage requirements refer to the pre-state model. The survivor
profile is inspected after the two head writes. Manager checks use the
profile digest and observation of the oracle, shared by every call (`e.votes`). -/
structure RetireContext (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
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
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → VerifierSound s b c m e k g

/-- A successful retirement is the deadline model's retirement step at the
block's time, with the decoded group, signed deadline and proof. -/
theorem retire_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (ctx : RetireContext s b d c m e reads) :
    ∃ g t, Deadline.step e (domain s) s.benvStat.time.toNat m (action s m g) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager e.votes t (witness s) = true := by
  obtain ⟨call,_,i,j,bridge⟩ := retire_bridge image fresh fork sel run data
  obtain ⟨_,src⟩ := ctx.source.row
  obtain ⟨_,dst⟩ := ctx.hint.row
  have issuer := ctx.pre _ _ src
  have law := read_law fork ctx.hash (by rw [rowId_actor]; exact call.signer)
    (by rw [rowId_actor]; rfl) ctx.genesis (profile_law fork ctx.hash (ctx.source.environment i))
  obtain ⟨k,_,facts⟩ := manager_facts i law
  obtain ⟨g,row,_⟩ := live_registration issuer facts.found
  have a := ctx.layout k g row _ _ dst
  have source : ∀ k n, live c (words s b) (actor s) = some (k,n) →
      reads (actor s) (scheme k.key) := by
    intro k n liveKey
    obtain ⟨h,found,_⟩ := live_registration issuer liveKey
    exact ctx.source.profile k h found
  have hint : ∀ k n, live c (words s d) (witness s) = some (k,n) →
      reads (witness s) (scheme k.key) := by
    intro k n liveKey
    by_cases same : (witness s).group = cdw s 36
    · have empty := (retire_group call a.hash same a.eraSlot (a.row 3 (by decide)) (a.hist same)).2.2.2.1
      rw [empty] at liveKey
      contradiction
    rw [other_group call a.hash a.eraSlot a.row (a.rest same 1 (by decide))] at liveKey
    obtain ⟨h,found,_⟩ := live_registration (ctx.pre _ _ dst) liveKey
    exact ctx.hint.profile k h found
  obtain ⟨_,h,t,_,step,rep,manager⟩ := bridge c m e reads ctx.hash ctx.genesis ctx.target ctx.pre source hint
    ctx.source.profile ctx.hint.profile (ctx.source.environment i) (ctx.hint.environment j)
    ctx.history ctx.layout ctx.sound
  exact ⟨h,t,step,rep,manager⟩

end Blanc.Lift.FlatSafeOwner.All
