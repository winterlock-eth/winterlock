import FlatV.RetireReceipt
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
    Rep c reads (words s b) m →
    (∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)) →
    (∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key)) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)) →
    (∀ k g, Agile.row m (witness s) = some (k,g) → reads (witness s) (scheme k.key)) →
    ReadLaw c e i → ReadLaw c e j → Canonical m (actor s) → Canonical m (witness s) →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      ∀ r v, reads r v → Lookup s b c m g r v) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → Encoding c m x k g ∧ AdapterSound c m e x k g) →
    ∃ k g t, Authorized s m e k g ((proofBytes s).map UInt8.toNat) ∧
      Agile.step e (domain s) m (.edit m.ledger.current.base.era
        ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager e t (witness s) = true := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := b) (r := actor s) (by rw [rowId_actor]; exact checks.issuer)
  obtain ⟨j⟩ := inspect (s := s) (b := d) (r := witness s) (by rw [rowId_witness]; exact checks.survivor)
  obtain ⟨x⟩ := invocation checks
  refine ⟨call,i,j,x,?_⟩
  intro c m e reads pre src dst coverSrc coverDst lawI lawJ keysI keysJ layout adapter
  obtain ⟨k,g,row,mgr,sep,surv⟩ := manager_pair call pre src dst lawI lawJ keysI keysJ
    (fun k g h => layout k g h (witness s))
  obtain ⟨codec,sound⟩ := adapter k g row
  have auth : Authorized s m e k g ((proofBytes s).map UInt8.toNat) :=
    ⟨row,mgr,verifier_of_answer codec sound,sep,surv⟩
  obtain ⟨t,step,rep,kept,_⟩ := call.step auth pre (coverSrc k g row) coverDst (layout k g row)
  exact ⟨k,g,t,auth,step,rep,kept⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_bridge
#eval Blanc.Lift.FlatSafeOwner.retireSelector
