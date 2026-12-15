import FlatV.RetireBridge
import FlatV.ConfigManager

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

/-- Both row coverage requirements refer to the pre-state model. The survivor
profile is inspected after the two head writes. -/
structure RetireContext (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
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
    ProfileMatches x.after (keyProfile s b c k) → AdapterSound c m e x k g

theorem retire_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (ctx : RetireContext s b d c m e reads) :
    ∃ g t, Agile.step e (domain s) m (.edit m.ledger.current.base.era
      ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager e t (witness s) = true := by
  obtain ⟨call,i,j,x,bridge⟩ := retire_bridge image fresh fork sel run
  obtain ⟨_,src⟩ := ctx.source.row
  obtain ⟨_,dst⟩ := ctx.hint.row
  have issuer := ctx.pre _ _ src
  have law := read_law fork ctx.hash (by rw [rowId_actor]; exact call.signer)
    (by rw [rowId_actor]; rfl) (profile_law fork ctx.hash (ctx.source.environment i))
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
    · have empty := (retire_group call a.hash same a.eraSlot (a.row 4 (by decide)) (a.hist same)).2.2.2.1
      rw [empty] at liveKey
      contradiction
    rw [other_group call a.hash a.eraSlot a.row (a.rest same 1 (by decide))] at liveKey
    obtain ⟨h,found,_⟩ := live_registration (ctx.pre _ _ dst) liveKey
    exact ctx.hint.profile k h found
  obtain ⟨_,h,t,_,result⟩ := bridge c m e reads ctx.hash ctx.target ctx.pre source hint
    ctx.source.profile ctx.hint.profile (ctx.source.environment i) (ctx.hint.environment j)
    ctx.history ctx.layout (ctx.sound x)
  exact ⟨h,t,result⟩

end Blanc.Lift.FlatSafeOwner.All
