import Flat.Agile.Evidence

namespace Flat.Agile
open Policy

variable {s t u : State} {e : Env} {d : Domain} {p : Local.Packet}
    {r : Row} {era : Reconcile.Plan} {a : Approval} {m : Demand}

theorem core_edit (ok : step e d s (.edit era p) r = some t) :
    Reconcile.edit (rules e d s.catalog) d.owner s.ledger.current.base era p =
      some t.ledger.current.base := by
  obtain ⟨_,hc,he⟩ := Option.map_eq_some_iff.mp (edited ok).2.2
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [← he]
  exact h

theorem core_reset {c : Reconcile.Consent} {x y : Sig}
    (ok : step e d s (.reset c x y) r = some t) :
    Reconcile.reset (rules e d s.catalog x y) d.owner d.chain s.ledger.current.base c =
      some t.ledger.current.base := by
  obtain ⟨_,hc,he⟩ := Option.map_eq_some_iff.mp (replaced ok).2
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [← he]
  exact h

theorem core_run (run : Run d s t) :
    Reconcile.Run d.owner d.chain s.ledger.current.base t.ledger.current.base := by
  induction run with
  | refl => exact .refl _
  | @next _ _ _ a _ _ h ih =>
    cases a with
    | configure _ _ => rw [(configured h).1]; exact ih
    | reset _ _ _ => exact .reconcile ih (core_reset h)
    | edit _ _ => exact .change ih (core_edit h)

theorem epoch_grows (run : Run d s t) (same : s.ledger.current.base.era = t.ledger.current.base.era)
    (g : Nat) :
    (s.ledger.current.base.book g).epoch ≤ (t.ledger.current.base.book g).epoch := by
  induction run with
  | refl => exact Nat.le_refl _
  | @next _ t u a _ past h ih =>
    cases a with
    | configure _ _ =>
      rw [(configured h).1] at same ⊢
      exact ih same
    | reset _ _ _ =>
      exact False.elim (Reconcile.retired (core_reset h) (.refl _)
        (Reconcile.monotone (core_run past)) same)
    | edit _ _ =>
      have he := Reconcile.edit_ok (core_edit h)
      have next := Local.epoch_mono (.next _ (.refl _) he.2.2) g
      exact Nat.le_trans (ih (same.trans he.2.1)) next

theorem group_retired {n : Nat} {f : Env} (ok : step e d s (.edit era p) r = some t)
    (op : p.req.op = .retire n) (later : Run d t u)
    (old : a.era = era) (group : a.group = p.req.target) (stamp : a.stamp.epoch ≤ n) :
    base f d u m a = false := by
  cases yes : base f d u m a with
  | false => rfl
  | true =>
    have he := Reconcile.edit_ok (core_edit ok)
    have current := (binding yes).2.2.2.2
    have same := he.2.1.trans (he.1.trans (old.symm.trans current))
    have grew := epoch_grows later same a.group
    rw [group,Local.written he.2.2,op,Local.result] at grew
    simp only [base,Reconcile.accepts,Local.accepts] at yes
    split at yes
    · simp at yes
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
      have ha := yes.2.2.1.1.2.2.1
      rw [group] at ha
      exact False.elim ((Nat.not_succ_le_self n) (Nat.le_trans grew (ha ▸ stamp)))

theorem reset_retired {c : Reconcile.Consent} {x y : Sig} {f : Env}
    (ok : step e d s (.reset c x y) r = some t) (later : Run d t u)
    (old : a.era.height ≤ s.ledger.current.base.era.height) : base f d u m a = false := by
  simp [base, Reconcile.stale_signature (core_reset ok) (core_run later) old]

/-- A manager may change verifier and public-key commitment atomically.
A new signature is required in the possession domain. No spare row,
unrelated group, Safe approval or new manager privilege is needed. -/
def rotation (s : State) (r : Row) (stamp : Local.Group) (rights : Rights) (id pk : Nat) :=
  Local.Request.mk r.group r.id stamp r.group
    (.set (s.ledger.current.base.book r.group) r.id (some ⟨.reusable id pk, rights⟩))

theorem rotate_manager {k : Credential} {stamp : Local.Group} {id pk : Nat} {x y : Sig}
    (live : row s r = some (k,stamp)) (mgr : manager e s r = true)
    (ordinary : k.rights.recover = false) (can : k.rights.rotateSelf = true) (next : active e s.catalog (.reusable id) = true)
    (prior : e.verify k.key (.edit d s.ledger.current.base.era
      (rotation s r stamp k.rights id pk)) x = true)
    (proof : e.verify (.reusable id pk) (.possession d s.ledger.current.base.era
      (rotation s r stamp k.rights id pk)) y = true) :
    ∃ t, step e d s (.edit s.ledger.current.base.era
      ⟨rotation s r stamp k.rights id pk,x,y⟩) r = some t ∧
      (∃ h, row t r = some (⟨.reusable id pk,k.rights⟩,h)) ∧
      t.catalog = s.catalog ∧
      ∀ j, j ≠ r → row t j = row s j := by
  obtain ⟨a,z,h,hm,scope,_,here⟩ := manager_live mgr
  rw [live] at h
  cases Option.some.inj h
  let req := rotation s r stamp k.rights id pk
  let st : Reconcile.State := ⟨s.ledger.current.base.era, Local.commit s.ledger.current.base.book req⟩
  let out : State := ⟨⟨⟨st,s.ledger.current.pending⟩,revised s.ledger req⟩,s.catalog⟩
  have written : row out r = some (⟨.reusable id pk,k.rights⟩,st.book r.group) := by
    simp [row,out,st,Local.commit,req,rotation,Local.result,Local.Group.get,
      Local.Group.put,Local.lookup]
  have target : manager e out r = true := by
    simp only [manager,written,Option.any_some]
    simp [scheme,kind,scope,hm,out,next]
  refine ⟨out,?_,⟨_,written⟩,rfl,?_⟩
  · have hc : candidate e d s (.edit s.ledger.current.base.era ⟨req,x,y⟩) = some out := by
      unfold row at live
      unfold rotation at prior proof
      simp [candidate,installable,req,rotation,scope,scheme,next,Policy.change,Recovery.edit,
        Reconcile.edit,Local.applyPacket,Local.ok,Local.issuer,live,Local.expectedState,
        Local.permission,allowed,can,Local.wellFormed,Credential.valid,ordinary,rules,checkKey,
        prior,proof,out,st]
      exact here
    simp [step,show rotation s r stamp k.rights id pk = req from rfl,hc,target]
  · intro j ne
    by_cases same : j.group = r.group
    · have diff : j.id ≠ r.id := by
        intro he
        exact ne (by cases j; cases r; simp only [Row.mk.injEq]; exact ⟨same,he⟩)
      simp [row,out,st,Local.commit,req,rotation,Local.result,same,Local.get_other _ _ diff]
    · simp [row,out,st,Local.commit,req,rotation,same]

end Flat.Agile
