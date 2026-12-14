import Flat.Agile.Model

namespace Flat.Agile
open Policy

variable {e f : Env} {d : Domain} {s t u : State} {a : Action} {r : Row} {v : Scheme}
  {p : Local.Packet} {era : Reconcile.Plan} {c : Reconcile.Consent} {x y : Sig}

theorem applied (ok : step e d s a r = some t) :
    candidate e d s a = some t ∧ manager e t r = true := by
  cases h : candidate e d s a <;> simp [step, h, Option.filter] at ok
  obtain ⟨hm,rfl⟩ := ok
  exact ⟨rfl,hm⟩

theorem manager_live (ok : manager e t r = true) :
    ∃ k stamp, row t r = some (k, stamp) ∧ k.rights.manage = true ∧
      k.rights.scope = .all ∧ kind (scheme k.key) = false ∧
      active e t.catalog (scheme k.key) = true := by
  cases h : row t r with
  | none => simp [manager,h] at ok
  | some pair =>
    rcases pair with ⟨k, stamp⟩
    simp [manager,h] at ok
    exact ⟨_,_,rfl,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem bootstrap_manager (p : Reconcile.Plan) (live : present e (scheme p.key) = true) :
    manager e (initial p) ⟨p.group,p.id⟩ = true := by
  simpa [manager, row, initial, beginAt, Recovery.idle, Reconcile.clean,
    Local.bootstrap, Local.Group.get, Local.Group.put, Local.lookup,
    active, only, kind, scheme, Reconcile.Plan.key] using live

/-- Structural availability at commit time, with no promise that an
external verifier or a device will still work at the next block. -/
theorem retained (run : Run d (initial era) t) (start : present e (scheme era.key) = true) :
    ∃ i k stamp, row t i = some (k,stamp) ∧ k.rights.manage = true ∧
      kind (scheme k.key) = false ∧ t.catalog (scheme k.key) = .enabled := by
  have witnessed : ∃ f i, manager f t i = true := by
    cases run with
    | refl => exact ⟨_,_,bootstrap_manager era start⟩
    | next _ h => exact ⟨_,_,(applied h).2⟩
  obtain ⟨_,i,hm⟩ := witnessed
  obtain ⟨k,stamp,hr,m,_,hk,ha⟩ := manager_live hm
  exact ⟨i,k,stamp,hr,m,hk,of_decide_eq_true (Bool.and_eq_true_iff.mp ha).1⟩

theorem enabled {z : Descriptor} (ok : active e s.catalog v = true)
    (obs : e.observe v = some z) :
    s.catalog v = .enabled ∧ z.oneTime = kind v ∧ e.digest z = ident v := by
  simpa [active,present,obs] using ok

/-- Only need collision freedom on the two descriptors actually compared. -/
theorem pinned {j k : Descriptor}
    (here : present e v = true) (there : present f v = true)
    (left : e.observe v = some j) (right : f.observe v = some k)
    (binding : e.digest j = f.digest k → j = k) : j = k := by
  simp [present,left] at here
  simp [present,right] at there
  exact binding (here.2.trans there.2.symm)

theorem configured {order : Order}
    (ok : step e d s (.configure order x) r = some t) :
    t.ledger = s.ledger ∧ t.catalog = toggle s.catalog order ∧
    manager e s order.signer = true ∧
    canSwitch order.action (s.catalog order.target) = true ∧
    order.era = s.ledger.current.base.era ∧
    ∃ k, row s order.signer = some (k,order.stamp) ∧
      e.verify k.key (.configure d order) x = true := by
  have hc := (applied ok).1
  simp only [candidate] at hc
  split at hc
  · rename_i h
    cases hc
    cases hr : row s order.signer with
    | none => simp [permitted,hr] at h
    | some pair =>
      rcases pair with ⟨k,stamp⟩
      simp only [permitted,hr,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨mgr,⟨rfl,era⟩⟩,phase⟩,_⟩,sig⟩ := h
      exact ⟨rfl,rfl,mgr,phase,era,k,rfl,sig⟩
  · contradiction

theorem edited (ok : step e d s (.edit era p) r = some t) :
    installable e s p.req.op = true ∧ s.catalog = t.catalog ∧
    change (rules e d s.catalog) d.owner s.ledger era p = some t.ledger := by
  have h := (applied ok).1
  simp only [candidate] at h
  split at h
  · obtain ⟨_,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by assumption, rfl, hc⟩
  · contradiction

theorem replaced (ok : step e d s (.reset c x y) r = some t) :
    t.catalog = afterReset s.catalog (scheme c.next.key) ∧
    replace (rules e d s.catalog x y) d.owner d.chain s.ledger c = some t.ledger := by
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp (applied ok).1
  exact ⟨rfl,h⟩

/-- All configuration updates are stutters in the original history model.
No path evidence can be supplied by a caller during a state update. -/
theorem projects (run : Run d s t) {clock : Nat} {facts : Recovery.Evidence}
    (start : Trace d.owner d.chain facts clock s.ledger) :
    Trace d.owner d.chain facts clock t.ledger := by
  induction run with
  | refl => exact start
  | @next _ _ _ a _ _ h ih =>
    cases a with
    | configure _ _ => rw [(configured h).1]; exact ih
    | edit _ _ => exact .update ih (edited h).2.2
    | reset _ _ _ => exact .direct ih (replaced h).2

theorem local_step (ok : step e d s (.edit era p) r = some t) :
    era = s.ledger.current.base.era ∧
    Local.applyPacket ((rules e d s.catalog).ordinary era) d.owner
      s.ledger.current.base.book p = some t.ledger.current.base.book := by
  obtain ⟨_,hc,he⟩ := Option.map_eq_some_iff.mp (edited ok).2.2
  rw [← he]
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨(Reconcile.edit_ok h).1.symm,(Reconcile.edit_ok h).2.2⟩

theorem issuer_active (ok : step e d s (.edit era p) r = some t) :
    ∃ k, Local.issuer s.ledger.current.base.book p.req = some (k,p.req.registration) ∧
      active e s.catalog (scheme k.key) = true ∧
      e.verify k.key (.edit d era p.req) p.sig = true := by
  obtain ⟨k,hi,_,_,_,ha⟩ := Local.authorized (local_step ok).2
  exact ⟨k, hi, Bool.and_eq_true_iff.mp ha⟩

theorem limited {k j : Credential} {prior : Local.Group} {i : Nat}
    (ok : step e d s (.edit era p) r = some t)
    (actor : Local.issuer s.ledger.current.base.book p.req = some (k,p.req.registration))
    (device : k.rights.manage = false) (op : p.req.op = .set prior i (some j)) :
    p.req.source = p.req.target ∧ Within j.rights k.rights ∧
    active e s.catalog (scheme j.key) = true := by
  have localOk := (local_step ok).2
  have inst := (edited ok).1
  rw [op] at inst
  exact ⟨Local.confined localOk actor device, Local.limited_grant localOk actor device op,
    (Bool.and_eq_true_iff.mp inst).1⟩

theorem reset_keys (ok : step e d s (.reset c x y) r = some t) :
    c.owner = d.owner ∧ c.chain = d.chain ∧
    t.ledger.current.base = Reconcile.clean c.next ∧
    active e s.catalog (scheme c.next.key) = true ∧
    e.verify c.next.key (.reset .accept c) y = true ∧
    ∃ k stamp, (s.ledger.current.base.book c.group).get c.id = some (k,stamp) ∧
      k.rights.canRelease = true ∧ active e s.catalog (scheme k.key) = true ∧
      e.verify k.key (.reset .release c) x = true := by
  obtain ⟨_,hc,he⟩ := Option.map_eq_some_iff.mp (replaced ok).2
  rw [← he]
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨ho,hn,_,_,_,ht,hp,k,stamp,hr,hm,_,ha⟩ := Reconcile.authorized h
  exact ⟨ho,hn,ht,(Bool.and_eq_true_iff.mp hp).1,(Bool.and_eq_true_iff.mp hp).2,
    k,stamp,hr,hm,Bool.and_eq_true_iff.mp ha⟩

theorem permanent (run : Run d s t) (dead : s.catalog v = .retired) :
    t.catalog v = .retired := by
  induction run with
  | refl => exact dead
  | @next _ _ _ a _ _ h ih =>
    cases a with
    | edit _ _ => rw [← (edited h).2.1,ih]
    | reset _ _ _ => simp [(replaced h).1,afterReset,ih]
    | configure order sig =>
      obtain ⟨_,update,_,prior,_⟩ := configured h
      by_cases same : v = order.target
      · rw [← same,ih] at prior
        cases act : order.action <;> simp [act,canSwitch] at prior
      · simp [update,toggle,same,ih]

theorem retired {order : Order}
    (ok : step e d s (.configure order x) r = some t)
    (off : order.action = .retire) (later : Run d t u) :
    u.catalog order.target = .retired := by
  apply permanent later
  simp [(configured ok).2.1,toggle,off,switchPhase]

theorem possession_required {old : Local.Group} {i id pk : Nat} {rights : Rights}
    (ok : step e d s (.edit era p) r = some t)
    (op : p.req.op = .set old i (some ⟨.reusable id pk, rights⟩)) :
    active e s.catalog (.reusable id) = true ∧
    e.verify (.reusable id pk) (.possession d era p.req) p.accept = true :=
  Bool.and_eq_true_iff.mp (Local.fresh_key (local_step ok).2 op)

theorem registered (run : Run d (initial era) t) :
    Local.Valid t.ledger.current.base.book := by
  induction run with
  | refl => exact Local.valid_initial _ _ _ _
  | @next _ _ _ a _ _ h ih =>
    cases a with
    | configure _ _ => rw [(configured h).1]; exact ih
    | edit _ _ => exact Local.valid_step ih (local_step h).2
    | reset _ _ _ => rw [(reset_keys h).2.2.1]; exact Local.valid_initial _ _ _ _

theorem known (run : Run d (initial era) t) : Policy.Known t.ledger :=
  Policy.known (projects run (facts := fun _ _ _ => false) (.genesis 0 era))

end Flat.Agile
