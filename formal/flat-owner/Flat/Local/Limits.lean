import Flat.Local.Safety

namespace Flat.Local
variable {w : Rules} {o : Nat} {b t u : Book} {p : Packet} {g i : Nat}
  {a k : Credential} {stamp : Group}

/-- A fresh row written by a non-manager can only be a self rotation
preserving rights or a transaction-only tree in the issuer's scope. -/
theorem limited_grant {prior : Group} (h : applyPacket w o b p = some t)
    (hi : issuer b p.req = some (a, p.req.registration))
    (hl : a.rights.manage = false) (hop : p.req.op = .set prior i (some k)) :
    Within k.rights a.rights := by
  obtain ⟨_, hx, _, hp, _⟩ := authorized h
  rw [hi] at hx
  cases Option.some.inj hx
  have hn := confined h hi hl
  by_cases he : p.req.actor = i
  · simp [permission, hn, hop, allowed, he] at hp
    rw [hp.2]
    exact Within.refl _
  · simp [permission, hn, hop, allowed, he, hl] at hp
    obtain ⟨_, _, _, htx, _, _, _, _, _, hv, _, hscope⟩ := limited_issue hp
    rw [Option.some.inj hv]
    exact payment_within htx hscope

inductive LimitedRun (w : Rules) (o : Nat) : Book → Book → Prop where
  | refl (b : Book) : LimitedRun w o b b
  | next {b t u : Book} (p : Packet) (a : Credential) :
      LimitedRun w o b t → issuer t p.req = some (a, p.req.registration) →
      a.rights.manage = false → applyPacket w o t p = some u → LimitedRun w o b u

/-- An original registration in the *same* group bounds the rights of any
current row after a sequence without manager authorization. -/
theorem no_growth (h : LimitedRun w o b t) (ht : (t g).get i = some (k, stamp)) :
    ∃ j a s, (b g).get j = some (a, s) ∧ Within k.rights a.rights := by
  induction h generalizing i k stamp with
  | refl => exact ⟨_, _, _, ht, Within.refl _⟩
  | next p a _ hi hl hs ih =>
    by_cases hn : g = p.req.target
    · subst g
      have same := confined hs hi hl
      rw [written hs] at ht
      cases hop : p.req.op with
      | retire _ => exact False.elim ((retire_authority hs hop).1 same)
      | set x j next =>
        rw [hop] at ht
        by_cases hij : i = j
        · subst j
          cases hv : next <;> simp [hv, result, Group.put, Group.get, lookup] at ht
          obtain ⟨rfl, _⟩ := ht
          have bound := limited_grant hs hi hl (hop.trans (by rw [hv]))
          unfold issuer at hi
          rw [same] at hi
          obtain ⟨_, _, _, ha, prev⟩ := ih hi
          exact ⟨_, _, _, ha, bound.trans prev⟩
        · simp only [result, get_other x next hij] at ht
          apply ih
          rw [exact_prior hs hop]
          exact ht
    · rw [unchanged hs hn] at ht
      exact ih ht

/-- Even an edit targeting a different group must be signed by a live
registration. Checking the destination's epoch alone would miss this. -/
theorem registration_epoch {x : Group} (h : x.get i = some (a, stamp)) :
    stamp.epoch = x.epoch := by
  rcases x with ⟨epoch, writes⟩
  simp only [Group.get] at h
  induction writes with
  | nil => contradiction
  | cons pair rest ih =>
    rcases pair with ⟨j, k⟩
    by_cases he : i = j
    · cases k <;> simp [lookup, he] at h
      rw [← h.2]
    · simp [lookup, he] at h
      exact ih h

theorem retired_issuer {q : Packet} {n : Nat}
    (h : applyPacket w o b p = some t) (hop : p.req.op = .retire n)
    (f : Run w o t u) (hs : q.req.source = p.req.target)
    (he : q.req.registration.epoch ≤ n) : applyPacket w o u q = none := by
  cases hr : applyPacket w o u q with
  | none => rfl
  | some _ =>
    obtain ⟨_, hx, _⟩ := authorized hr
    unfold issuer at hx
    rw [hs] at hx
    rw [registration_epoch hx] at he
    exact False.elim (Nat.not_lt_of_ge he (retired h hop f))

end Flat.Local
