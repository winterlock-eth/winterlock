import Flat.Reconcile.Props

namespace Flat.Reconcile
variable {o n : Nat} {s t : State} {w : Rules} {domain : Plan} {p : Local.Packet}

/-- No manager can authorize an edit and no manager or recovery credential
can release a reset with the available evidence. This includes absent pre-signed
recovery. Other keys may still be online. -/
def Lost (w : Rules) (o n : Nat) (s : State) : Prop :=
  ∀ g i a stamp, (s.book g).get i = some (a, stamp) → a.rights.canRelease = true →
    (∀ r sig, Local.permission a r = true → (w.ordinary s.era).authorize a.key o r sig = false) ∧
    (∀ c, c.owner = o → c.chain = n → w.signed a.key .release c = false)

theorem no_consent (lost : Lost w o n s) (c : Consent) :
    reset w o n s c = none := by
  cases h : reset w o n s c with
  | none => rfl
  | some _ =>
    obtain ⟨ho, hn, _, _, _, _, _, a, stamp, hrow, hm, _, release⟩ := authorized h
    rw [(lost _ _ a stamp hrow hm).2 c ho hn] at release
    contradiction

/-- A non-manager cannot mint a replacement manager by exercising its
remaining registration permissions. -/
theorem still_lost (lost : Lost w o n s) (h : edit w o s domain p = some t) :
    Lost w o n t := by
  obtain ⟨hd, ht, he⟩ := edit_ok h
  obtain ⟨actor, hi, _, permitted, _, signed⟩ := Local.authorized he
  have noRelease : actor.rights.canRelease = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    have denied := (lost _ _ _ _ hi hm).1 p.req p.sig permitted
    rw [hd, signed] at denied
    contradiction
  have limited := (Bool.or_eq_false_iff.mp noRelease).1
  intro g i a stamp ha hm
  rw [ht]
  apply lost g i a stamp _ hm
  by_cases hg : g = p.req.target
  · subst g
    rw [Local.written he] at ha
    cases hop : p.req.op with
    | retire _ =>
      exact False.elim ((Local.retire_authority he hop).1 (Local.confined he hi limited))
    | set x j next =>
      rw [hop] at ha
      by_cases hij : i = j
      · subst j
        cases hv : next <;> simp [hv, Local.result, Local.Group.get, Local.Group.put, Local.lookup] at ha
        obtain ⟨rfl, _⟩ := ha
        have bound := Local.limited_grant he hi limited (hop.trans (by rw [hv]))
        have bad : actor.rights.canRelease = true :=
          Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hm).imp bound.manage bound.recover)
        rw [noRelease] at bad
        contradiction
      · rw [Local.exact_prior he hop]
        simpa only [Local.result, Local.get_other x next hij] using ha
  · rwa [Local.unchanged he hg] at ha

/-- Arbitrarily many local edits with this evidence cannot restore lost
authority. The premise changes if an independent recovery route is added
or the user finds a previously unavailable manager signature. -/
theorem lost_after_edits (lost : Lost w o n s) (ps : List (Plan × Local.Packet))
    (h : follow w o s ps = some t) (c : Consent) : reset w o n t c = none := by
  induction ps generalizing s with
  | nil =>
    change some s = some t at h
    cases Option.some.inj h
    exact no_consent lost c
  | cons pair rest ih =>
    cases he : edit w o s pair.1 pair.2 with
    | none => simp [follow, List.foldlM, he] at h
    | some u =>
      apply ih (still_lost lost he)
      simpa [follow, List.foldlM, he] using h

/-- If two holders have identical authenticated evidence, the contract has
no additional observation of which person submitted a reset. -/
theorem identical_evidence {v : Rules} (same : w.signed = v.signed) (c : Consent) :
    reset w o n s c = reset v o n s c := by
  cases w
  cases v
  dsimp only at same
  cases same
  rfl

end Flat.Reconcile
