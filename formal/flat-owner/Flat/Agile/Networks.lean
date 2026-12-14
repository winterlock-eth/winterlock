import Flat.Agile.Lifetime

namespace Flat.Agile
open Policy

variable {e f : Env} {d b : Domain} {s t u v : State} {r j : Row}
  {c k : Reconcile.Consent} {x y w z : Sig}

/-- A local signature packet for a reset cannot execute on another chain. -/
theorem local_reset (left : step e d s (.reset c x y) r = some t)
    (right : step f b u (.reset c w z) j = some v) : d = b := by
  obtain ⟨ho,hn,_⟩ := reset_keys left
  obtain ⟨hp,hq,_⟩ := reset_keys right
  cases d; cases b
  simp only [Domain.mk.injEq]
  exact ⟨ho.symm.trans hp,hn.symm.trans hq⟩

theorem bans_exactly (catalog : Catalog) (next a : Scheme) :
    afterReset catalog next a = .retired ↔ catalog a = .retired := by
  by_cases dead : catalog a = .retired
  · simp [afterReset,dead]
  by_cases eq : a = next <;> simp [afterReset,only,dead,eq] at *

/-- Matching the successor plan restores the same credentials, but matching
the whole local verifier catalogue requires matching permanent bans too.
This intentionally does not assert equality of authorization paths. -/
theorem reset_agreement (left : step e d s (.reset c x y) r = some t)
    (right : step f b u (.reset k w z) j = some v) (next : c.next = k.next) :
    t.ledger.current.base = v.ledger.current.base ∧
    (t.catalog = v.catalog ↔ ∀ a, s.catalog a = .retired ↔ u.catalog a = .retired) := by
  constructor
  · rw [(reset_keys left).2.2.1,(reset_keys right).2.2.1,next]
  rw [(replaced left).1,(replaced right).1,next]
  constructor
  · intro same a
    rw [← bans_exactly s.catalog (scheme k.next.key),same,bans_exactly]
  · intro same
    funext a
    simp only [afterReset,same a]

theorem same_enabled_after_reset (left : step e d s (.reset c x y) r = some t)
    (a : Scheme) : t.catalog a = .enabled ↔ a = scheme c.next.key := by
  have ha := (reset_keys left).2.2.2.1
  have live : s.catalog (scheme c.next.key) = .enabled :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1
  rw [(replaced left).1]
  by_cases eq : a = scheme c.next.key
  · simp [afterReset,only,eq,live]
  by_cases dead : s.catalog a = .retired <;> simp [afterReset,only,eq,dead]

/-- At every step the signer has authority at the time of verification.
A separate policy may reject the way the successor was appointed. -/
theorem reset_history (left : step e d s (.reset c x y) r = some t)
    {a : Credential} {stamp : Local.Group} {past : Path}
    (live : (s.ledger.current.base.book c.group).get c.id = some (a,stamp))
    (prior : s.ledger.paths c.group c.id = some past) :
    t.ledger.paths c.next.group c.next.id =
      some ((.release,scheme a.key) :: (.acceptance,scheme c.next.key) :: past) := by
  obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp (replaced left).2
  rw [← he]
  simp [Policy.singleton,extend,live,prior]

/-- A non-manager cannot toggle a verifier, even with a valid signature. -/
theorem cannot_configure {order : Order} {key : Credential} {stamp : Local.Group}
    (live : row s order.signer = some (key,stamp)) (limited : key.rights.manage = false) :
    step e d s (.configure order x) r = none := by
  simp [step,candidate,permitted,manager,live,limited]

theorem requires_descriptor {order : Order} (ok : step e d s (.configure order x) r = some t)
    (on : order.action = .enable) : present e order.target = true := by
  have hc := (applied ok).1
  simp only [candidate] at hc
  split at hc
  · rename_i h
    cases hr : row s order.signer <;> simp [permitted,hr,on] at h
    exact h.1.2
  · contradiction

/-- A chain can adopt a retirement even when that verifier has never
been deployed there. The surviving manager uses a different scheme. -/
theorem align {a : Scheme} {key : Credential} {stamp : Local.Group}
    (live : row s r = some (key,stamp)) (mgr : manager e s r = true)
    (other : scheme key.key ≠ a) (notYet : s.catalog a ≠ .retired)
    (auth : e.verify key.key (.configure d ⟨s.ledger.current.base.era,r,stamp,a,.retire⟩) x = true) :
    ∃ t, step e d s (.configure ⟨s.ledger.current.base.era,r,stamp,a,.retire⟩ x) r = some t ∧
      t.ledger = s.ledger ∧ t.catalog a = .retired ∧ ∀ i, i ≠ a → t.catalog i = s.catalog i := by
  let ord : Order := ⟨s.ledger.current.base.era,r,stamp,a,.retire⟩
  let out : State := ⟨s.ledger,toggle s.catalog ord⟩
  have legal : canSwitch .retire (s.catalog a) = true := by
    cases hv : s.catalog a <;> simp [hv,canSwitch] at *
  have perm : permitted e d s ord x = true := by
    simp [permitted,ord,live,mgr,auth,legal]
  have keep : manager e out r = true := by
    have lookup : row out r = some (key,stamp) := live
    simp only [manager,lookup,live,Option.any_some] at mgr ⊢
    simpa [active,out,toggle,ord,other] using mgr
  refine ⟨out,?_,rfl,?_,?_⟩
  · change step e d s (.configure ord x) r = some out
    have hc : candidate e d s (.configure ord x) = some out := by simp [candidate,perm,out]
    simp [step,hc,keep]
  · simp [out,toggle,ord,switchPhase]
  · intro i ne
    simp [out,toggle,ord,ne]

end Flat.Agile
