import Flat.External.Journal

namespace Flat.External
open Agile Policy

/-- A path is supported by individual inclusions, without trusting a
party to enumerate every event, prove absence, or identify the latest row. -/
inductive Route (j : Journal) : Option Ref → Path → Prop where
  | endAt : Route j none []
  | via {l : Link} {i : Ref} {xs : Path} : l ∈ j → l.child = i →
      Route j l.parent xs → Route j (some i) (l.facts ++ xs)

variable {j : Journal} {ref : Option Ref} {xs ys : Path} {d : Domain}
  {s t : Agile.State} {p : Reconcile.Plan} {e : Env} {r : Row}

theorem unique (ok : Unique j) (one : Route j ref xs) (two : Route j ref ys) : xs = ys := by
  induction one generalizing ys with
  | endAt => cases two; rfl
  | @via l i xs hl child _ ih =>
    cases two with
    | @via other _ _ hother same next =>
      have eq := ok l hl other hother (child.trans same.symm)
      subst other
      rw [ih next]

theorem keep (old : Route j ref xs) (event : Option Link) : Route (record j event) ref xs := by
  induction old with
  | endAt => exact .endAt
  | via hl he _ ih =>
    apply Route.via _ he ih
    cases event <;> simp [record,hl]

def Complete (d : Domain) (s : Agile.State) (j : Journal) :=
  ∀ g i k stamp, (s.ledger.current.base.book g).get i = some (k,stamp) →
    ∃ xs, s.ledger.paths g i = some xs ∧
      Route j (some (name d s.ledger.current.base.era.height g i stamp)) xs

theorem clean {plan : Reconcile.Plan} (state : s.ledger.current.base = Reconcile.clean plan)
    (paths : s.ledger.paths = Policy.singleton plan (some xs))
    (route : Route j (some (origin d plan)) xs) : Complete d s j := by
  intro g i k stamp hr
  rw [state] at hr ⊢
  obtain ⟨rfl,rfl,_⟩ := Reconcile.sole_registration hr
  simp [Reconcile.clean,Local.bootstrap,Local.Group.get,Local.Group.put,Local.lookup] at hr
  rw [← hr.2]
  exact ⟨xs,by simp [paths,Policy.singleton],route⟩

theorem parent {g i : Nat} {k : Credential} {stamp : Local.Group}
    (prior : Complete d s j) (live : (s.ledger.current.base.book g).get i = some (k,stamp))
    (child : Ref) (role : Use) (extra : Path) :
    ∃ xs, extend s.ledger g i role extra = some xs ∧
      Route (record j (issue d (erase s) g i child role extra)) (some child) xs := by
  obtain ⟨old,hist,route⟩ := prior _ _ _ _ live
  refine ⟨((role,scheme k.key) :: extra) ++ old,?_,?_⟩
  · simp [extend,live,hist]
  · let event : Link := ⟨child,some (name d s.ledger.current.base.era.height g i stamp),
      (role,scheme k.key) :: extra⟩
    have issued : issue d (erase s) g i child role extra = some event := by
      simp [issue,erase,live,event]
    rw [issued]
    exact .via (l := event) (by simp [record]) rfl (keep route (some event))

theorem edit_complete {era : Reconcile.Plan} {packet : Local.Packet}
    (prior : Complete d s j) (ok : Agile.step e d s (.edit era packet) r = some t) :
    Complete d t (record j (emitted d (erase s) (.edit era packet))) := by
  have he := Reconcile.edit_ok (core_edit ok)
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp (edited ok).2.2
  have paths : t.ledger.paths = revised s.ledger packet.req := by rw [← eq]
  obtain ⟨issuer,hi,_⟩ := Local.authorized he.2.2
  intro g i k stamp live
  rw [paths,he.2.1]
  by_cases hg : g = packet.req.target
  · subst g
    rw [Local.written he.2.2] at live
    cases hop : packet.req.op with
    | retire n => rw [hop] at live; contradiction
    | set x id after =>
      rw [hop] at live
      by_cases same : i = id
      · subst i
        cases after with
        | none => simp [Local.result,Local.Group.put,Local.Group.get,Local.lookup] at live
        | some a =>
          have sat : stamp = x.put id (some a) := by
            simp [Local.result,Local.Group.put,Local.Group.get,Local.lookup] at live
            exact live.2.symm
          rw [sat]
          simp only [revised,hop,ne_eq,not_true_eq_false,↓reduceIte,Option.bind_some,emitted]
          exact parent prior hi _ _ _
      · rw [← Local.exact_prior he.2.2 hop] at live
        simp only [Local.result,Local.get_other _ _ same] at live
        obtain ⟨xs,hx,old⟩ := prior _ _ _ _ live
        exact ⟨xs,by simp [revised,hop,same,hx],keep old _⟩
  · rw [Local.unchanged he.2.2 hg] at live
    obtain ⟨xs,hx,old⟩ := prior _ _ _ _ live
    exact ⟨xs,by simp [revised,hg,hx],keep old _⟩

theorem complete (run : History d p s j) : Complete d s j := by
  induction run with
  | start =>
    apply clean (plan := p) (xs := [(.bootstrap,scheme p.key)]) rfl rfl
    exact .via (l := genesis d p) (by simp) rfl .endAt
  | @next s t e a r j _ ok ih =>
    cases a with
    | configure _ _ =>
      intro g i k stamp live
      rw [(configured ok).1] at live ⊢
      exact ih g i k stamp live
    | edit _ _ => exact edit_complete ih ok
    | reset c x y =>
      obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp (replaced ok).2
      obtain ⟨_,_,state,_,_,_,_,live,_⟩ := reset_keys ok
      obtain ⟨xs,hx,route⟩ := parent ih live (origin d c.next) .release [(.acceptance,scheme c.next.key)]
      exact clean state (by rw [← he]; exact congrArg (Policy.singleton c.next) hx) route

end Flat.External
