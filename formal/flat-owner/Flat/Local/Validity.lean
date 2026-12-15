import Flat.Local.Limits
import Flat.Payments

namespace Flat.Local
variable {b t : Book} {w : Rules} {o chain g i : Nat} {p : Packet} {stamp : Group}

def Valid (b : Book) : Prop :=
  ∀ g i a x, (b g).get i = some (a,x) → a.valid = true

theorem valid_initial (group id verifier pk : Nat) : Valid (bootstrap group id verifier pk) := by
  intro j l a x h
  by_cases hg : j = group <;> by_cases hi : l = id <;>
    simp [bootstrap, hg, hi, Group.get, Group.put, lookup] at h
  rw [← h.1]; rfl

theorem valid_step (base : Valid b) (h : applyPacket w o b p = some t) : Valid t := by
  intro j l a x hr
  by_cases hj : j = p.req.target
  · subst j
    rw [written h] at hr
    cases hop : p.req.op with
    | retire n => simp [hop, result, Group.get, lookup] at hr
    | set prev id after =>
      rw [hop] at hr
      by_cases hl : l = id
      · cases after <;> simp [result, Group.get, Group.put, lookup, hl] at hr
        obtain ⟨_,_,_,_,hw,_⟩ := authorized h
        rw [← hr.1]
        simp only [wellFormed, hop, Bool.and_eq_true] at hw
        exact hw.1
      · apply base p.req.target l a x
        rw [exact_prior h hop]
        simpa only [result, get_other prev after hl] using hr
  · apply base j l a x
    rwa [unchanged h hj] at hr

theorem valid_run (base : Valid b) (run : Run w o b t) : Valid t := by
  induction run with
  | refl => exact base
  | next _ _ step ih => exact valid_step ih step

/-- Apply the payment restriction to the actual independent-group verifier. -/
theorem one_time_scope {q : Query} {v root start height : Nat} {r : Rights} {x : Group}
    (valid : Valid b) (yes : accepts w o chain b g stamp q = true)
    (live : (b g).get q.id = some (⟨.wots v root start height,r⟩,x)) :
    r = payment q.account ∧ q.account.chain = chain ∧ x = stamp ∧ height > 0 ∧
    ∃ n k, q.purpose = .tx n k ∧ start ≤ n ∧ n - start < 2 ^ (height - 1) ∧
      (w.approvals g stamp).wots v root o q.id q.gen q.account start height
        ((n - start) * 2 + k.val) q.hash q.sig = true := by
  have hv := valid _ _ _ _ live
  cases hs : r.scope <;> simp [Credential.valid,hs,Credential.treeFor] at hv
  obtain ⟨positive,eq⟩ := hv
  simp only [accepts,live,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨hc,hx,_,_⟩,hp⟩,sig⟩ := yes
  cases hq : q.purpose <;> simp [check,hq] at sig
  simp [permits, eq, hq, payment, Scope.allows] at hp
  exact ⟨by rw [eq,hp],hc,hx,positive,_,_,rfl,sig.1.1,sig.1.2,sig.2⟩

end Flat.Local
