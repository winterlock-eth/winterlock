import FlatV.PresenceVerifier
import FlatV.PresenceEnvironment
import FlatV.Enrollment
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

/-- Authority refinement for this execution. The witnesses come from the
bytecode. Interpretation laws concern only their specific observations. -/
theorem retire_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) :
    Retired s b d ∧ ∃ (i : Inspection s b (actor s)) (j : Inspection s d (witness s)) (x : Invocation s b),
    ∀ (c : Codec) (m : Agile.State) (e : Agile.Env) (reads : Agile.Row → Scheme → Prop),
    c.slot = mapSlot → TargetEpoch c s b m → Rep c reads (words s b) m →
    (∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)) →
    (∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key)) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)) →
    (∀ k g, Agile.row m (witness s) = some (k,g) → reads (witness s) (scheme k.key)) →
    ProfileEnvironment c e i → ProfileEnvironment c e j →
    (∃ plan, Agile.Run (domain s) (Agile.initial plan) m) →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      ∀ r v, reads r v → Lookup s b c m g r v) →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      ProfileMatches x.after (keyProfile s b c k) → AdapterSound c m e x k g) →
    ∃ k g t, Authorized s m e k g ((proofBytes s).map UInt8.toNat) ∧
      Agile.step e (domain s) m (.edit m.ledger.current.base.era
        ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager e t (witness s) = true := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := b) (r := actor s) (by rw [rowId_actor]; exact checks.issuer)
  obtain ⟨j⟩ := inspect (s := s) (b := d) (r := witness s) (by rw [rowId_witness]; exact checks.survivor)
  obtain ⟨x⟩ := invocation checks
  refine ⟨call,i,j,x,?_⟩
  intro c m e reads hash target pre src dst coverSrc coverDst envI envJ history layout adapter
  obtain ⟨plan,run⟩ := history
  have keys := canonical_reachable run
  have lawI := read_law fork hash (by rw [rowId_actor]; exact call.signer)
    (by rw [rowId_actor]; rfl) (profile_law fork hash envI)
  have lawJ := read_law fork hash (by rw [rowId_witness]; exact call.survivor)
    (by rw [rowId_witness]; rfl) (profile_law fork hash envJ)
  obtain ⟨k,g,row,mgr,sep,surv⟩ := manager_pair call pre src dst lawI lawJ (keys _) (keys _)
    (fun k g h => layout k g h (witness s))
  have kind : Agile.kind (scheme k.key) = false := by
    simp [Agile.manager,row] at mgr
    exact mgr.1.2
  have answer := verifier_payload fork call hash x (pre _ _ (coverSrc k g row)) target row kind
  have pinned := verifier_code fork call hash x (pre _ _ (coverSrc k g row)) row kind
  have auth : Authorized s m e k g ((proofBytes s).map UInt8.toNat) :=
    ⟨row,mgr,verifier_of_answer answer (adapter k g row pinned),sep,surv⟩
  obtain ⟨t,step,rep,kept,_⟩ := call.step auth pre (coverSrc k g row) coverDst (layout k g row)
  exact ⟨k,g,t,auth,step,rep,kept⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_bridge
#eval Blanc.Lift.FlatSafeOwner.retireSelector
