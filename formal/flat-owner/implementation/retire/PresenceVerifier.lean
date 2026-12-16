import FlatV.PresenceProfile

/-! The verifier call performs its own presence check (`_verify`): a
configured profile passes `Profiles.check`, whose first test is
`Profiles.present` (entry 194); a built-in profile passes
`Profiles.checkBuiltin`, whose first test is the pinned verifier's code hash.
These lemmas turn either test into `ObservedMatches` at the state of the
check; the call-level results `verifier_code` and `verifier_direct` wrap them
once the invocation record (sets S and V) exposes the two tests. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Profiles.present` returned true on a loaded profile: the adapter and the
dependency carry their pinned code and are not delegations; the test leaves
the account state as it was. -/
theorem check_presence {ptr : Nat} {q : Profile} (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: tag :: S) M G) t_3464_c194 (.returned d))
    (accepted : d.stack.head? ≠ some 0) :
    d.state = b.state ∧ ProfileMatches b q ∧ ProfileDirect b q := by
  obtain ⟨a,m,g,sa,_,rfl⟩ := presentRun fork wf at_ run
  by_cases h : ProfilePresent b q
  · exact ⟨sa,presence_check at_.adapterBound at_.dependencyBound h⟩
  · rw [St.stack] at accepted
    simp only [h, ↓reduceIte, List.head?_cons] at accepted
    exact (accepted (by decide)).elim

/-- The same at the state after the test (the account state is unchanged). -/
theorem check_presence_after {ptr : Nat} {q : Profile} (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: tag :: S) M G) t_3464_c194 (.returned d))
    (accepted : d.stack.head? ≠ some 0) : ProfileMatches d q ∧ ProfileDirect d q := by
  obtain ⟨st,m,dr⟩ := check_presence fork wf at_ run accepted
  exact ⟨m.transport st.symm,dr.transport st.symm⟩

/-- A configured profile accepted by `Profiles.present`, as `_present` reads it. -/
theorem table_observed {id : Nat} {q : Profile} (hb : builtinCode id = 0)
    (m : ProfileMatches b q) (dr : ProfileDirect b q) : ObservedMatches b id q :=
  Or.inr ⟨hb,m,dr⟩

/-- `checkBuiltin`'s first test passed: the built-in profile is observed. -/
theorem builtin_observed {id : Nat} (hb : builtinCode id ≠ 0)
    (hash : extHash b (Nat.toB256 (builtinProfile (builtinCode id)).dependency).toAdr =
      Nat.toB256 (builtinProfile (builtinCode id)).dependencyRuntime) (w : Nat → Nat) :
    ObservedMatches b id (profileWord w id) := by
  unfold profileWord
  rw [ite_eq_left hb]
  exact Or.inl ⟨hb,hash⟩

/-- A configured profile's adapter runs its own code: no delegation premise
is needed for the call to the adapter. -/
theorem observed_direct {id : Nat} {q : Profile} (hb : builtinCode id = 0)
    (h : ObservedMatches b id q) :
    getDelegatedCodeAddress (b.getCode (Nat.toB256 q.adapter).toAdr) = none := by
  rcases h with ⟨n,_⟩ | ⟨_,_,dr⟩
  · exact (n hb).elim
  · exact dr.1

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.check_presence_after
#print axioms Blanc.Lift.FlatSafeOwner.builtin_observed
