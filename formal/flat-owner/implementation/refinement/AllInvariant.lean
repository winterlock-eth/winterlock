import FlatV.AllMember

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {p : Reconcile.Plan} {w : Flat.Storage.Words}

/-- State passed between successful calls in a fixed owner and chain domain.
Only the represented reads and the bounded live rows are carried. The history
is a run of the deadline model: every step happened at its block's time within
its signed deadlines (`Deadline.forget` gives the deadline-free run). -/
structure Invariant (dom : Agile.Domain) (p : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (w : Flat.Storage.Words) (c : Codec) (m : Agile.State) : Prop where
  rep : Rep c reads w m
  history : Deadline.Run dom (Agile.initial p) m
  bounded : Bounded m

/-- The creation postcondition (one storage word, the genesis computed from the
member's key) represents the initial book of the genesis plan. -/
theorem initial (dom : Agile.Domain)
    (raw : ∀ r q, reads r q → BootstrapReads c w r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId) :
    Invariant dom (firstPlan genesisId c.genesis) reads w c (Agile.initial (firstPlan genesisId c.genesis)) :=
  ⟨Flat.Storage.bootstrap raw named,.refl _,Bounded.initial _⟩

theorem invariant (before : Invariant (domain s) p reads (words s b) c m)
    (result : Result s b d c m e reads) :
    ∃ c' t, Invariant (domain s) p reads (words s d) c' t := by
  rcases result with ⟨_,_,_,c',t,_,step,post,_,bound⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · exact ⟨c',t,post,.next before.history step,bound⟩
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact ⟨c,m,before⟩

/-- Method-local conditions can use the represented history, without any
premise about the new model state or the height of the signature row. -/
theorem advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (before : Invariant (domain s) p reads (words s b) c m)
    (checks : Rep c reads (words s b) m → Deadline.Run (domain s) (Agile.initial p) m →
      Conditions s b d c m e reads) :
    Result s b d c m e reads ∧ ∃ c' t, Invariant (domain s) p reads (words s d) c' t := by
  have result := refines (s := s) (c := c) (m := m) (e := e) (reads := reads)
    image fresh fork data ⟨checks before.rep before.history,before.bounded⟩ run
  exact ⟨result,invariant before result⟩

end Blanc.Lift.FlatSafeOwner.All
