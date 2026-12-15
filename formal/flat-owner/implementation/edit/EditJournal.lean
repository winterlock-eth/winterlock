import FlatV.EditOpening

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}
  {plans : Nat → Nat} {heads : Stamp.Heads} {j : External.Journal} {p : Reconcile.Plan}

/-- The ghost registration table agrees with replay at every live name.
No assumption on stale rows or on the contents of the new journal. -/
def Linked (s : Sevm) (c : Codec) (m : Agile.State) (plans : Nat → Nat)
    (heads : Stamp.Heads) (j : External.Journal) : Prop :=
  ∀ r a h, Agile.row m r = some (a,h) →
    c.stamp m.ledger r h ≠ 0 ∧
    (Stamp.replay (mix s plans) heads j (some (refAt s m r h))).val = c.stamp m.ledger r h

theorem edit_journal (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b d c m e reads)
    (hist : External.History (domain s) p m j) (found : Agile.row m (actor s) = some (k,g))
    (priorLinks : Linked s c m plans heads j)
    (plan : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era)
    (head : keyWord s 68 0 ≠ 0 → (heads (refAt s m (target s) (newPrefix s d m))).val =
      historyHead (target s).group (newPrefix s d m)) :
    let t := updated s d m g
    let journal := External.record j (External.emitted (domain s) (External.erase m) (action s d m g))
    External.History (domain s) p t journal ∧
    Linked s (nextCodec s c m k g (replacement s d)) t plans heads journal := by
  obtain ⟨k',g',issuer,_,bytes,step,_⟩ := edit_bridge image fresh fork sel run ctx
  rw [found] at issuer
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj issuer)
  refine ⟨.next hist step,?_⟩
  intro r a h live
  have event := edit_emitted (d := d) found
  rw [event]
  change _ ∧ (Stamp.replay _ _ _ (some (refAt s m r h))).val = _
  by_cases same : r = target s
  · subst r
    rw [updated_target] at live
    by_cases zero : keyWord s 68 0 = 0
    · simp [replacement,zero] at live
    have prefixEq : h = newPrefix s d m := by
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp live
      exact (Prod.mk.inj eq).2.symm
    subst h
    obtain ⟨_,dst⟩ := ctx.dest
    have old := prior ctx.hash ctx.head (ctx.pre _ _ (ctx.issuer k g found)) (ctx.pre _ _ dst) found
    have bind := stamp_bind image fresh fork sel ctx.sep.apart run old ctx.head bytes zero
    rw [ite_eq_right zero]
    refine ⟨?_,replay_eq zero plan (head zero) (priorLinks _ _ _ found).2⟩
    exact fun bad => (edit_live image fresh fork sel zero ctx.sep run).1.stamp (bind.symm.trans bad)
  rw [updated_other same] at live
  obtain ⟨nz,replay⟩ := priorLinks r a h live
  simp only [nextCodec,stamp_stable same]
  refine ⟨nz,?_⟩
  split_ifs
  · exact replay
  have ne : some (refAt s m r h) ≠ some (link s d m k g).child := by
    intro eq
    have he := Option.some.inj eq
    exact same (congrArg₂ Agile.Row.mk (congrArg External.Ref.group he) (congrArg External.Ref.id he))
  simp only [External.record,Stamp.replay,List.foldr_cons,Stamp.update,ite_eq_right ne]
  exact replay

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_journal
