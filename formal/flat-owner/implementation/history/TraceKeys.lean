import FlatV.TraceOrigin

namespace Flat.Agile.Provenance
set_option autoImplicit false
open Policy
variable {E : Evidence} {d : Domain} {first era : Reconcile.Plan}
  {s t : State} {e : Env} {survivor r : Row} {k actor : Credential}
  {g old : Local.Group} {p : Local.Packet} {c : Reconcile.Consent} {x y : Sig}

private theorem clean
    (live : ((Reconcile.clean era).book r.group).get r.id = some (k,g)) :
    r = home era ∧ k = managerKey era ∧ g = firstStamp era := by
  obtain ⟨hg,hi,_⟩ := Reconcile.sole_registration live
  have hr : r = home era := by cases r; simp_all only [home]
  subst r
  simp [Reconcile.clean,home,Local.bootstrap,Local.Group.get,Local.Group.put,Local.lookup] at live
  exact ⟨rfl,live.1.symm,by
    simp [← live.2,firstStamp,Reconcile.clean,Local.bootstrap,Local.Group.put]⟩

private theorem grant (ok : step e d s (.edit era p) survivor = some t)
    (pins : Pins E d s e (.edit era p)) (target : r.group = p.req.target)
    (op : p.req.op = .set old r.id (some k)) :
    ∃ actor, Grant E d s era r k (Local.result p.req.op) actor p := by
  obtain ⟨current,localOk⟩ := local_step ok
  obtain ⟨who,source,_,allowed,_,verified⟩ := Local.authorized localOk
  have pre := Local.exact_prior localOk op
  have proof := (Bool.and_eq_true_iff.mp verified).2
  refine ⟨who,⟨⟨e,survivor,t,ok⟩,current,target.symm,?_,rfl,source,allowed,
    pins _ _ _ (.issue op source) proof,?_⟩⟩
  · rw [target,pre,op]
  intro v pk he
  cases k with
  | mk key rights =>
    cases he
    exact pins _ _ _ (.possess op) (possession_required ok op).2

private theorem reset (ok : step e d s (.reset c x y) survivor = some t)
    (pins : Pins E d s e (.reset c x y)) :
    ∃ actor g, Reset E d s c actor g x y := by
  obtain ⟨own,chain,prior,head,newer,_,accept,who,stamp,source,allowed,changed,release⟩ :=
    Reconcile.authorized (core_reset ok)
  refine ⟨who,stamp,⟨⟨e,survivor,t,ok⟩,own,chain,prior,head,by rwa [prior],source,allowed,changed,
    pins _ _ _ (.release source) ?_, pins _ _ _ .accept ?_⟩⟩
  · exact (Bool.and_eq_true_iff.mp release).2
  · exact (Bool.and_eq_true_iff.mp accept).2

/-- Each lookup either survived the last packet with the same registration,
or reads exactly the credential and stamp installed by the packet. -/
private theorem updated (ok : step e d s (.edit era p) survivor = some t)
    (pins : Pins E d s e (.edit era p)) (live : row t r = some (k,g)) :
    row s r = some (k,g) ∨ ∃ actor, Grant E d s era r k g actor p := by
  have localOk := (local_step ok).2
  unfold row at live ⊢
  by_cases target : r.group = p.req.target
  · rw [target,Local.written localOk] at live
    cases op : p.req.op with
    | retire epoch =>
      simp [op,Local.result,Local.Group.get,Local.lookup] at live
    | set prev id after =>
      by_cases named : r.id = id
      · subst id
        cases after with
        | none => simp [op,Local.result,Local.Group.get,Local.Group.put,Local.lookup] at live
        | some next =>
          have found : (next,Local.result p.req.op) = (k,g) := by
            rw [op] at live ⊢
            simpa only [Local.result,Local.Group.get,Local.Group.put,Local.lookup,
              ↓reduceIte,Option.map_some,Option.some.injEq] using live
          cases found
          exact .inr (grant ok pins target op)
      left
      rw [target,Local.exact_prior localOk op]
      simpa only [op,Local.result,Local.get_other prev after named] using live
  left
  rwa [Local.unchanged localOk target] at live

/-- Provenance follows live lookups across every step. Retirement and
deletion cannot introduce credentials, and reset starts a new book. -/
theorem keys_valid (hist : History E d first s) (found : row s r = some (k,g)) :
    Origin E d first s.ledger.current.base.era r k g := by
  induction hist generalizing r k g with
  | initial =>
    obtain ⟨rfl,rfl,rfl⟩ := clean (era := first) (r := r) found
    exact .initial
  | @next s t e act survivor past ok pins ih =>
    cases act with
    | configure order sig =>
      unfold row at found
      rw [(configured ok).1] at found ⊢
      exact ih found
    | edit era packet =>
      obtain ⟨now,later,_⟩ := Reconcile.edit_ok (core_edit ok)
      rw [later]
      rcases updated ok pins found with before | ⟨who,proof⟩
      · exact ih before
      rw [now]
      exact .grant past proof (now ▸ ih proof.source)
    | reset c x y =>
      have fresh := (reset_keys ok).2.2.1
      unfold row at found
      rw [fresh] at found ⊢
      obtain ⟨rfl,rfl,rfl⟩ := clean (r := r) found
      obtain ⟨who,stamp,proof⟩ := reset ok pins
      exact .reset past proof (by rw [proof.prior]; exact ih proof.source)

end Flat.Agile.Provenance
