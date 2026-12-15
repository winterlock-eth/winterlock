import Flat.Local.Replay

namespace Flat.Local
variable {w : Rules} {o : Nat} {b t u : Book} {p : Packet} {g : Nat}

theorem confined {k : Credential} (h : applyPacket w o b p = some t)
    (hi : issuer b p.req = some (k, p.req.registration))
    (hl : k.rights.manage = false) : p.req.source = p.req.target := by
  obtain ⟨_, ha, _, hp, _⟩ := authorized h
  rw [hi] at ha
  cases Option.some.inj ha
  by_cases hn : p.req.source = p.req.target
  · exact hn
  · simp [permission, hn, hl] at hp

theorem retire_authority {n : Nat} (h : applyPacket w o b p = some t)
    (hop : p.req.op = .retire n) :
    p.req.source ≠ p.req.target ∧
    ∃ k, issuer b p.req = some (k, p.req.registration) ∧ k.rights.manage = true := by
  obtain ⟨k, hi, _, hp, _⟩ := authorized h
  by_cases hn : p.req.source = p.req.target
  · simp [permission, hn, hop] at hp
  · exact ⟨hn, k, hi, by simpa [permission, hn] using hp⟩

theorem fresh_key {prior : Group} {i verifier pk : Nat} {r : Rights}
    (h : applyPacket w o b p = some t)
    (hop : p.req.op = .set prior i (some ⟨.reusable verifier pk, r⟩)) :
    w.possess (.reusable verifier pk) o p.req p.accept = true := by
  obtain ⟨_, _, _, _, hw, _⟩ := authorized h
  simp only [wellFormed, hop, Bool.and_eq_true] at hw
  exact hw.2

def Manager (b : Book) : Prop :=
  ∃ g i k stamp, (b g).get i = some (k, stamp) ∧ k.rights.manage = true

theorem initial (group id verifier pk : Nat) : Manager (bootstrap group id verifier pk) := by
  refine ⟨group, id, ⟨.reusable verifier pk, {manage := true, rotateSelf := true}⟩,
    bootstrap group id verifier pk group, ?_, rfl⟩
  simp [bootstrap, Group.put, Group.get, lookup]

theorem get_other {i j : Nat} (x : Group) (k : Option Credential) (hn : i ≠ j) :
    (x.put j k).get i = x.get i := by
  simp [Group.put, Group.get, lookup, hn]

theorem manager_step (hm : Manager b) (h : applyPacket w o b p = some t) : Manager t := by
  obtain ⟨a, hi, _, hp, _⟩ := authorized h
  by_cases hn : p.req.source = p.req.target
  · cases hop : p.req.op with
    | retire n => exact False.elim ((retire_authority h hop).1 hn)
    | set x i next =>
      have prior := exact_prior h hop
      have hw : t p.req.target = x.put i next := by rw [written h, hop]; rfl
      obtain ⟨j, l, k, stamp, hrow, hmanage⟩ := hm
      by_cases hj : j = p.req.target
      · subst j
        rw [prior] at hrow
        by_cases hl : l = i
        · subst l
          by_cases ha : p.req.actor = i
          · unfold issuer at hi
            rw [hn, prior, ha, hrow] at hi
            cases Option.some.inj hi
            cases hv : next <;> simp [permission, hn, hop, allowed, ha, hv] at hp
            rename_i newKey
            refine ⟨p.req.target, i, newKey, t p.req.target, ?_, ?_⟩
            · simp [hw, hv, Group.get, Group.put, lookup]
            · rw [hp.2]
              exact hmanage
          · have admin : a.rights.manage = true := by
              simpa [permission, hn, hop, allowed, ha, hrow, canIssue] using hp
            refine ⟨p.req.target, p.req.actor, a, p.req.registration, ?_, admin⟩
            unfold issuer at hi
            rw [hn, prior] at hi
            rw [hw, get_other x next ha, hi]
        · exact ⟨p.req.target, l, k, stamp, by rw [hw, get_other x next hl, hrow], hmanage⟩
      · exact ⟨j, l, k, stamp, by rw [unchanged h hj, hrow], hmanage⟩
  · have admin : a.rights.manage = true := by simpa [permission, hn] using hp
    exact ⟨_, _, a, _, by rw [unchanged h hn]; exact hi, admin⟩

theorem manager_survives (hm : Manager b) (h : Run w o b t) : Manager t := by
  induction h with
  | refl => exact hm
  | next _ _ hs ih => exact manager_step ih hs

/-- Within an epoch the group's write history can only grow. -/
theorem grow (h : Run w o b t) (same : (b g).epoch = (t g).epoch) :
    (b g).writes.length ≤ (t g).writes.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | next p prev hs ih =>
    by_cases hn : g = p.req.target
    · subst g
      have earlier := epoch_mono prev p.req.target
      rw [written hs] at same ⊢
      cases hop : p.req.op with
      | set x i next =>
        rw [exact_prior hs hop] at ih
        simp only [hop, result, Group.put] at same
        exact Nat.le_succ_of_le (ih same)
      | retire n =>
        obtain ⟨_, _, he, _⟩ := authorized hs
        simp [hop, expectedState] at he
        simp only [hop, result] at same
        omega
    · rw [unchanged hs hn] at same ⊢
      exact ih same

/-- Prevents a second application and also excludes a different request
signed against the same prior state. -/
theorem prior_spent {prior : Group} {i : Nat} {k : Option Credential}
    (h : applyPacket w o b p = some t) (hop : p.req.op = .set prior i k)
    (f : Run w o t u) : u p.req.target ≠ prior := by
  intro he
  have hw : t p.req.target = prior.put i k := by rw [written h, hop]; rfl
  have same : (t p.req.target).epoch = (u p.req.target).epoch := by rw [hw, he]; rfl
  have hg := grow f same
  rw [hw, he] at hg
  exact Nat.not_succ_le_self _ hg

theorem once (h : applyPacket w o b p = some t) (f : Run w o t u) :
    applyPacket w o u p = none := by
  cases hr : applyPacket w o u p with
  | none => rfl
  | some _ =>
    cases hop : p.req.op with
    | set _ _ _ => exact False.elim (prior_spent h hop f (exact_prior hr hop))
    | retire _ =>
      obtain ⟨_, _, he, _⟩ := authorized hr
      simp [hop, expectedState] at he
      exact False.elim (Nat.ne_of_gt (retired h hop f) he)

end Flat.Local
