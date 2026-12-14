import Flat.Props

namespace Flat

variable {w : World} {o : Nat} {d : Bool} {s t : State} {c : Call} {i : Nat} {e : Entry}

/-- A limited issuer must already have transaction rights for the exact
account. A new WOTS credential can never itself issue another credential. -/
theorem limited_issue {r : Rights} {op : Change} (h : canIssue d r op = true) :
    d = true ∧ op.before = none ∧ r.issueTree = true ∧ r.tx = true ∧
    ∃ a verifier root start height, op.after = some ⟨.wots verifier root start height, payment a⟩ ∧
      height > 0 ∧ r.scope.allows a = true := by
  cases hb : op.before <;> cases hn : op.after <;> simp [canIssue, hb, hn] at h
  rename_i k
  cases hscope : k.rights.scope <;> simp [hscope] at h
  rename_i a
  obtain ⟨⟨⟨⟨hd, hi⟩, ht⟩, ha⟩, hk⟩ := h
  cases hkey : k.key <;> simp [Credential.treeFor, hkey] at hk
  rename_i verifier root start height
  refine ⟨hd, rfl, hi, ht, a, verifier, root, start, height, ?_, hk.1, ha⟩
  rw [← hk.2, ← hkey]

/-- Every granted permission is bounded by the previous actor's permissions
when that actor is not a manager. The comparison includes account scope. -/
structure Within (small large : Rights) : Prop where
  manage : small.manage = true → large.manage = true
  recover : small.recover = true → large.recover = true
  rotateSelf : small.rotateSelf = true → large.rotateSelf = true
  issueTree : small.issueTree = true → large.issueTree = true
  sign : ∀ q, permits small q = true → permits large q = true

theorem Within.refl (r : Rights) : Within r r := ⟨id, id, id, id, fun _ => id⟩

theorem Within.trans {r p q : Rights} (h : Within r p) (g : Within p q) : Within r q :=
  ⟨g.manage ∘ h.manage, g.recover ∘ h.recover, g.rotateSelf ∘ h.rotateSelf, g.issueTree ∘ h.issueTree,
    fun x => g.sign x ∘ h.sign x⟩

theorem payment_within {a : Account} {r : Rights}
    (ht : r.tx = true) (hs : r.scope.allows a = true) : Within (payment a) r := by
  refine ⟨by simp [payment], by simp [payment], by simp [payment], by simp [payment], ?_⟩
  intro q hq
  cases hp : q.purpose <;> simp [permits, payment, hp, Scope.allows] at hq
  simp [permits, hp, ht, ← hq, hs]

/-- A call under a non-manager registration. Keep the actual actor as a
premise, so the trace cannot silently switch to a management credential. -/
def Limited (s : State) (c : Call) : Prop :=
  ∃ a, s.atId c.op.actor = some a ∧ a.cred.rights.manage = false

theorem limited_step (h : step w o d s c = some t) (hl : Limited s c)
    (ht : t.atId i = some e) :
    ∃ j b, s.atId j = some b ∧ Within e.cred.rights b.cred.rights := by
  rcases fresh h ht with old | ⟨_, hk, _⟩
  · exact ⟨_, _, old, Within.refl _⟩
  obtain ⟨a, ha, _, hp, _⟩ := authorized h
  obtain ⟨b, hb, hm⟩ := hl
  rw [ha] at hb
  cases Option.some.inj hb
  refine ⟨_, _, ha, ?_⟩
  by_cases hi : c.op.actor = c.op.target
  · obtain ⟨k, hv, _, hr⟩ := self_rotate hp hi
    rw [hk] at hv
    rw [← Option.some.inj hv] at hr
    rw [hr]
    exact Within.refl _
  · simp [allowed, hi, hm] at hp
    obtain ⟨_, _, _, htx, x, _, root, start, height, hx, _, hscope⟩ := limited_issue hp
    rw [hk] at hx
    rw [Option.some.inj hx]
    exact payment_within htx hscope

inductive LimitedSteps (w : World) (o : Nat) (d : Bool) : State → State → Prop where
  | refl (s : State) : LimitedSteps w o d s s
  | tail {s t u : State} (c : Call) : LimitedSteps w o d s t →
      Limited t c → step w o d t c = some u → LimitedSteps w o d s u

/-- After any sequence without a manager, each surviving credential's
rights fit within one original credential's rights. No union of scopes. -/
theorem no_growth (h : LimitedSteps w o d s t) (ht : t.atId i = some e) :
    ∃ j b, s.atId j = some b ∧ Within e.cred.rights b.cred.rights := by
  induction h generalizing i e with
  | refl => exact ⟨_, _, ht, Within.refl _⟩
  | tail _ _ hl hs ih =>
    obtain ⟨_, _, hb, hw⟩ := limited_step hs hl ht
    obtain ⟨_, _, ha, hw'⟩ := ih hb
    exact ⟨_, _, ha, hw.trans hw'⟩

/-- Even the key of a management registration stays unchanged. -/
theorem managers_fixed (h : LimitedSteps w o d s t) (hm : e.cred.rights.manage = true) :
    t.atId i = some e ↔ s.atId i = some e := by
  induction h with
  | refl => rfl
  | @tail y z call _ hl hs ih =>
    rw [← ih]
    by_cases hi : i = call.op.target
    · obtain ⟨a, ha, hb, hp, _, _, he⟩ := authorized hs
      obtain ⟨b, hx, hm'⟩ := hl
      rw [ha] at hx
      cases Option.some.inj hx
      have noOld : y.atId i ≠ some e := by
        intro hh
        rw [hi] at hh
        by_cases same : call.op.actor = call.op.target
        · rw [same, hh] at ha
          cases Option.some.inj ha
          simp_all
        · simp [allowed, same, hm'] at hp
          rw [hb, (limited_issue hp).2.1] at hh
          contradiction
      simp only [iff_false_intro noOld, iff_false]
      intro hh
      rcases fresh hs hh with old | ⟨_, hk, _⟩
      · exact noOld old
      by_cases same : call.op.actor = call.op.target
      · obtain ⟨k, hv, _, hr⟩ := self_rotate hp same
        rw [hk] at hv
        rw [← Option.some.inj hv] at hr
        simp [hr, hm'] at hm
      · simp [allowed, same, hm'] at hp
        obtain ⟨_, _, _, _, _, _, _, _, _, hv, _⟩ := limited_issue hp
        rw [hk] at hv
        simp [Option.some.inj hv, payment] at hm
    · rw [unchanged hs hi]

end Flat
