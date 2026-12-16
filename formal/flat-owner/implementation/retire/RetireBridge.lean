import FlatV.DigestProof
import FlatV.RetireReceipt
import FlatV.Enrollment
import Flat.Agile.Deadline

/-! Authority refinement for a successful retirement, with the signed deadline:
the call is the deadline model's step at the block's time. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {registration : Local.Group}

/-- The model's retirement call: the edit with a `retire` operation, the grant's deadline
and the decoded proof as its signature. -/
def action (s : Sevm) (m : Agile.State) (g : Local.Group) : Deadline.Action :=
  .edit m.ledger.current.base.era (request s m g) ⟨deadlineOf s, (proofBytes s).map UInt8.toNat⟩ []

/-- Manager checks consult only the profile digest and observation, which every
per-call oracle shares. -/
theorem manager_signing (e : Deadline.Env) (a : Deadline.Action) (t : Agile.State) (row : Agile.Row) :
    Agile.manager (e.signing a) t row = Agile.manager e.votes t row := rfl

theorem deadline_step {e : Deadline.Env} {dom : Agile.Domain} {now : Nat} {a : Deadline.Action}
    {t : Agile.State} {row : Agile.Row}
    (ok : Agile.step (e.signing a) dom m (Deadline.plain a) row = some t) (cur : ∀ x ∈ a.deadlines, now ≤ x) :
    Deadline.step e dom now m a row = some t := by
  unfold Deadline.step
  rw [ite_eq_left (Deadline.current_iff.mpr cur)]
  exact ok

/-- The model part of the bridge: from the two manager inspections, the block time
within the deadline and the verifier's answer read as the deadline oracle. -/
theorem retire_model (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (i : Inspection s b (actor s)) (j : Inspection s d (witness s))
    (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop)
    (hash : c.slot = mapSlot) (genB : GenesisOf s b c) (genD : GenesisOf s d c)
    (pre : Rep c reads (words s b) m)
    (src : ∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key))
    (dst : ∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key))
    (coverSrc : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key))
    (coverDst : ∀ k g, Agile.row m (witness s) = some (k,g) → reads (witness s) (scheme k.key))
    (envI : ProfileEnvironment c e.votes i) (envJ : ProfileEnvironment c e.votes j)
    (history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m)
    (layout : ∀ k g, Agile.row m (actor s) = some (k,g) → ∀ r v, reads r v → Lookup s b c m g r v)
    (now : Nat) (current : now ≤ deadlineOf s)
    (verified : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
      e.signed k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) (deadlineOf s)
        ((proofBytes s).map UInt8.toNat) = true) :
    ∃ k g t, Authorized s m (e.signing (action s m g)) k g ((proofBytes s).map UInt8.toNat) ∧
      Deadline.step e (domain s) now m (action s m g) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager (e.signing (action s m g)) t (witness s) = true := by
  obtain ⟨plan,run⟩ := history
  have keys := canonical_reachable run
  have lawI := read_law fork hash (by rw [rowId_actor]; exact call.signer)
    (by rw [rowId_actor]; rfl) genB (profile_law fork hash envI)
  have lawJ := read_law fork hash (by rw [rowId_witness]; exact call.survivor)
    (by rw [rowId_witness]; rfl) genD (profile_law fork hash envJ)
  obtain ⟨k,g,row,mgr,sep,surv⟩ := manager_pair call pre src dst lawI lawJ (keys _) (keys _)
    (fun k g h => layout k g h (witness s))
  have kind : Agile.kind (scheme k.key) = false := by
    simp [Agile.manager,row] at mgr
    exact mgr.1.2
  have auth : Authorized s m (e.signing (action s m g)) k g ((proofBytes s).map UInt8.toNat) := by
    refine ⟨row,by rw [manager_signing]; exact mgr,?_,sep,by rw [manager_signing]; exact surv⟩
    simp only [Deadline.Env.signing, Deadline.managed, action, Deadline.deadlineOf, ↓reduceIte]
    exact verified k g row kind
  obtain ⟨t,step,rep,kept,_⟩ := call.step auth pre (coverSrc k g row) coverDst (layout k g row)
  exact ⟨k,g,t,auth,deadline_step step (by simp [action, Deadline.Action.deadlines, current]),rep,kept⟩

/-- A successful retirement at PC 0 of the pinned runtime is the deadline model's
retirement step at the block's time, under the interpretation laws: the issuer and
the survivor are inspected as managers, and for every
model state, codec and oracle that represent the pre-state the step succeeds, keeps
the representation and leaves the survivor a manager. -/
theorem retire_bridge (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (span : (proofPtr s).toNat + (proofLen s).toNat < 2^256) :
    Retired s b d ∧ s.benvStat.time.toNat ≤ deadlineOf s ∧
    ∃ (i : Inspection s b (actor s)) (j : Inspection s d (witness s)),
    ∀ (c : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    c.slot = mapSlot → GenesisOf s b c → TargetEpoch c s b m → Rep c reads (words s b) m →
    (∀ k n, live c (words s b) (actor s) = some (k,n) → reads (actor s) (scheme k.key)) →
    (∀ k n, live c (words s d) (witness s) = some (k,n) → reads (witness s) (scheme k.key)) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key)) →
    (∀ k g, Agile.row m (witness s) = some (k,g) → reads (witness s) (scheme k.key)) →
    ProfileEnvironment c e.votes i → ProfileEnvironment c e.votes j →
    (∃ plan, Agile.Run (domain s) (Agile.initial plan) m) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → ∀ r v, reads r v → Lookup s b c m g r v) →
    (∀ k g, Agile.row m (actor s) = some (k,g) → VerifierSound s b c m e k g) →
    ∃ k g t, Authorized s m (e.signing (action s m g)) k g ((proofBytes s).map UInt8.toNat) ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m g) (witness s) = some t ∧
      Rep c reads (words s d) t ∧ Agile.manager (e.signing (action s m g)) t (witness s) = true := by
  obtain ⟨call,checks⟩ := retire_checked image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := b) (r := actor s)
    (by rw [rowId_actor]; have := call.signer; omega) (by rw [rowId_actor]; exact checks.issuer)
  obtain ⟨j⟩ := inspect (s := s) (b := d) (r := witness s)
    (by rw [rowId_witness]; have := call.survivor; omega) (by rw [rowId_witness]; exact checks.survivor)
  obtain ⟨x⟩ := invocation checks
  refine ⟨call,checks.current,i,j,?_⟩
  intro c m e reads hash genB target pre src dst coverSrc coverDst envI envJ history layout sound
  exact retire_model fork call i j e reads hash genB (genB.keep call.code) pre src dst coverSrc coverDst
    envI envJ history layout _ checks.current (fun k g row kind =>
      verifier_of_answer fork call hash genB x (pre _ _ (coverSrc k g row)) target row kind span
        (sound k g row))

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_bridge
#eval Blanc.Lift.FlatSafeOwner.retireSelector
