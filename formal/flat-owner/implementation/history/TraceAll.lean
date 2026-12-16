import FlatV.TraceVote
import FlatV.AllInvariant

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {first : Reconcile.Plan} {w : Flat.Storage.Words}
  {dom : Agile.Domain} {E : Agile.Provenance.Evidence}

/-- The same representation, deadline-model run and height bounds as Invariant.
The trace additionally remembers the interpretation of credential signatures:
each step of `history` is the deadline-free step of a deadline-model step. -/
structure SignedInvariant (E : Agile.Provenance.Evidence) (dom : Agile.Domain)
    (first : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (w : Flat.Storage.Words) (c : Codec) (m : Agile.State) : Prop where
  rep : Rep c reads w m
  run : Deadline.Run dom (Agile.initial first) m
  history : History E dom first m
  bounded : Bounded m

theorem SignedInvariant.invariant (before : SignedInvariant E dom first reads w c m) :
    Invariant dom first reads w c m :=
  ⟨before.rep,before.run,before.bounded⟩

theorem SignedInvariant.initial (init : Invariant dom first reads w c (Agile.initial first)) :
    SignedInvariant E dom first reads w c (Agile.initial first) :=
  ⟨init.rep,init.history,.initial,init.bounded⟩

/-- Only decoded installation and reset statements need an interpretation,
under the oracle that binds the call's deadlines. Views, signature queries and
transitions that remove keys need none. -/
def SignaturePins (E : Agile.Provenance.Evidence) (s : Sevm) (b : Devm) (c : Codec)
    (m : Agile.State) (e : Deadline.Env) : Prop :=
  ∀ a r c', Decodes s b c m a r c' → Pins E (domain s) m (e.signing a) (Deadline.plain a)

theorem signed_invariant (before : SignedInvariant E (domain s) first reads (words s b) c m)
    (pins : SignaturePins E s b c m e) (result : Result s b d c m e reads) :
    ∃ c' t, SignedInvariant E (domain s) first reads (words s d) c' t := by
  rcases result with ⟨_,_,_,c',t,decoded,step,post,_,bound⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · exact ⟨c',t,post,.next before.run step,
      .next before.history (Deadline.lands step).2 (pins _ _ _ decoded),bound⟩
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact ⟨c,m,before⟩

theorem advance_signed (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (before : SignedInvariant E (domain s) first reads (words s b) c m)
    (checks : Rep c reads (words s b) m → Deadline.Run (domain s) (Agile.initial first) m →
      Conditions s b d c m e reads)
    (pins : SignaturePins E s b c m e) :
    Result s b d c m e reads ∧ ∃ c' t, SignedInvariant E (domain s) first reads (words s d) c' t := by
  have result := (advance image fresh fork data run before.invariant checks).1
  exact ⟨result,signed_invariant before pins result⟩

/-- Both signature selectors identify a row whose complete authority
comes from the initial manager and prior signed installations or resets. -/
theorem approval_origin (history : History E (domain s) first m)
    (result : Result s b d c m e reads) (sel : Sign.Selector s) :
    d.getStor = b.getStor ∧ d.output = Sign.magic s ∧ Sign.Envelope s b ∧
    ∃ k g, Agile.row m (Sign.signer s) = some (k,g) ∧
      Origin E (domain s) first m.ledger.current.base.era (Sign.signer s) k g ∧
      Sign.modelDigest s c m g = Sign.signedDigest s b ∧
      Agile.base e.votes (domain s) m (Sign.demand s) (Sign.request s m g) = true := by
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,out,env,k,g,found,checked⟩ | ⟨other,_⟩
  · unfold Sign.Selector at sel
    cases decoded <;>
      simp only [Config.selector,Edit.selector,Reset.selector,retireSelector] at * <;> omega
  · exact ⟨same,out,env,k,g,found,keys_valid history found,checked⟩
  unfold Other at other
  unfold Sign.Selector at sel
  omega

end Blanc.Lift.FlatSafeOwner.All
