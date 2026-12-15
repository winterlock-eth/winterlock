import FlatV.RetireAuthority

/-! All manager rows in every reachable Agile state have global scope and
reusable keys. The statement covers inactive profiles too. It is an invariant
of the reference machine. Relating a deployed history to such a run still
requires the constructor and transition refinements. -/
namespace Blanc.Lift.FlatSafeOwner
open Flat Flat.Policy
set_option autoImplicit false

variable {m t : Agile.State} {e : Agile.Env} {d : Agile.Domain}
  {a : Agile.Action} {survivor : Agile.Row} {plan : Reconcile.Plan}

private theorem clean_managers (p : Reconcile.Plan) (h : m.ledger.current.base = Reconcile.clean p) :
    ∀ r, Canonical m r := by
  intro r k g live _
  unfold Agile.row at live
  rw [h] at live
  by_cases group : r.group = p.group <;> by_cases id : r.id = p.id <;>
    simp [Reconcile.clean, Local.bootstrap, group, id, Local.Group.get, Local.Group.put, Local.lookup] at live
  rw [← live.1]
  exact ⟨rfl,rfl⟩

/-- A managing key must pass both installation checks. A WOTS credential
requires a single account scope, while management requires global scope. -/
theorem enrollment_manager {p : Local.Packet} {old : Local.Group} {i : Nat} {k : Credential}
    (ok : Agile.step e d m (.edit plan p) survivor = some t)
    (write : p.req.op = .set old i (some k)) (manage : k.rights.manage = true) :
    k.rights.scope = .all ∧ Agile.kind (scheme k.key) = false := by
  have inst := (Agile.edited ok).1
  simp [write, Agile.installable, manage] at inst
  obtain ⟨_,_,_,_,wf,_⟩ := Local.authorized (Agile.local_step ok).2
  simp only [Local.wellFormed,write,Bool.and_eq_true] at wf
  refine ⟨inst.2,?_⟩
  cases key : k.key with
  | reusable => rfl
  | wots =>
    have valid := wf.1
    simp [Credential.valid,key,inst.2] at valid

/-- An accepted step preserves the invariant from any canonical starting
book. No restriction is needed on unrelated rows or on signature oracles. -/
theorem canonical_step (base : ∀ r, Canonical m r)
    (ok : Agile.step e d m a survivor = some t) : ∀ r, Canonical t r := by
  cases a with
  | configure =>
    intro r
    unfold Canonical Agile.row
    rw [(Agile.configured ok).1]
    exact base r
  | reset c => exact clean_managers c.next (Agile.reset_keys ok).2.2.1
  | edit era p =>
    intro r k g live manage
    have step := (Agile.local_step ok).2
    unfold Agile.row at live
    by_cases group : r.group = p.req.target
    · rw [group, Local.written step] at live
      cases op : p.req.op with
      | retire => simp [op,Local.result,Local.Group.get,Local.lookup] at live
      | set old i next =>
        rw [op,Local.result] at live
        by_cases id : r.id = i
        · cases next <;> simp [id,Local.Group.get,Local.Group.put,Local.lookup] at live
          exact enrollment_manager ok (by rw [op,live.1]) manage
        · rw [Local.get_other old next id] at live
          apply base r k g _ manage
          unfold Agile.row
          rwa [group, Local.exact_prior step op]
    · rw [Local.unchanged step group] at live
      exact base r k g live manage

theorem canonical_run (base : ∀ r, Canonical m r) (run : Agile.Run d m t) :
    ∀ r, Canonical t r := by
  induction run with
  | refl => exact base
  | next _ step ih => exact canonical_step ih step

/-- Bootstrap and reset construct a reusable manager directly from the plan.
No extra row premise is needed for either manager lookup in retireGroup. -/
theorem canonical_reachable (run : Agile.Run d (Agile.initial plan) m) : ∀ r, Canonical m r :=
  canonical_run (clean_managers plan rfl) run

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.enrollment_manager
#print axioms Blanc.Lift.FlatSafeOwner.canonical_step
#print axioms Blanc.Lift.FlatSafeOwner.canonical_reachable
