import FlatV.EditPrior
import FlatV.EditJournal

/-! Connect the stored stamp to the reference journal. This is a proof
about authenticated openings, independent of how an indexer finds them. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}
  {plans : Nat → Nat} {heads : Stamp.Heads} {j : External.Journal} {p : Reconcile.Plan}

def link (s : Sevm) (d : Devm) (m : Agile.State) (k : Credential) (g : Local.Group) : External.Link :=
  ⟨refAt s m (target s) (newPrefix s d m), some (refAt s m (actor s) g),
    (.grant,scheme k.key) :: Policy.possession (installed s d)⟩

theorem edit_emitted (found : Agile.row m (actor s) = some (k,g)) :
    External.emitted (domain s) (External.erase m) (Deadline.plain (action s d m g)) =
      if keyWord s 68 0 = 0 then none else some (link s d m k g) := by
  unfold Agile.row at found
  rw [plain_action]
  unfold packet changeRequest link newPrefix
  split_ifs with zero <;>
    simp only [External.emitted,External.issue,External.erase,found,Option.map_some,
      replacement,zero,↓reduceIte,refAt]

theorem replay_eq (nz : keyWord s 68 0 ≠ 0)
    (plan : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era)
    (head : (heads (refAt s m (target s) (newPrefix s d m))).val =
      historyHead (target s).group (newPrefix s d m))
    (parent : (Stamp.replay (mix s plans) heads j (some (refAt s m (actor s) g))).val =
      c.stamp m.ledger (actor s) g) :
    (Stamp.replay (mix s plans) heads (link s d m k g :: j)
      (some (refAt s m (target s) (newPrefix s d m)))).val =
    nextStamp s c m k g (replacement s d) (updated s d m g).ledger (target s) (newPrefix s d m) := by
  change (Stamp.update _ _ (Stamp.replay (mix s plans) heads j) (link s d m k g)
      (some (refAt s m (target s) (newPrefix s d m)))).val = _
  simp only [Stamp.update,Stamp.item,link,↓reduceIte,mix,head,parent,nextStamp]
  have next : replacement s d = some (installed s d) := ite_eq_right nz
  rw [next]
  simp only [refAt,External.name,plan,Policy.possession,possessionFact]
  cases key : (installed s d).key <;> rfl

/-- For an installation, the model's emitted link specifies both log
topics via replay. Only the issuer's old replay result and the plan and
head at the new name are inputs. Receipt availability is separate. -/
theorem edit_replay_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (codec : c.head = historyHead)
    {v u : Scheme} (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (found : Agile.row m (actor s) = some (k,g))
    (plan : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era)
    (head : (heads (refAt s m (target s) (newPrefix s d m))).val =
      historyHead (target s).group (newPrefix s d m))
    (parent : (Stamp.replay (mix s plans) heads j (some (refAt s m (actor s) g))).val =
      c.stamp m.ledger (actor s) g) :
    let l := link s d m k g
    let dest := rowId ⟨l.child.group,l.child.id⟩
    let ctx := contextHash (domainWord s (plans l.child.era)) dest
      (heads l.child).val l.child.epoch l.child.index
    let prior := (Stamp.replay (mix s plans) heads j l.parent).val
    let stamp := (Stamp.replay (mix s plans) heads (l :: j) (some l.child)).val
    External.emitted (domain s) (External.erase m) (Deadline.plain (action s d m g)) = some l ∧
    d.logs = b.logs ++ [installedLog s (Nat.toB256 stamp) (Nat.toB256 prior)
      (Nat.toB256 ctx) (Nat.toB256 (factHash 1 (Agile.ident (scheme k.key))))
      (Nat.toB256 (possessionFact (installed s d))),
      writtenLog s (Nat.toB256 dest) (Nat.toB256 stamp) (toU8 (keyBytes (replacement s d)))] := by
  refine ⟨(edit_emitted found).trans (ite_eq_right nz),?_⟩
  have next := replay_eq (k := k) nz plan head parent
  unfold link at next
  simp only [link,next,parent,head]
  simp only [refAt,External.name,plan]
  exact edit_install_model_logs image fresh fork sel nz sep run hash genesis codec src dst found

/-- A stored, live registration has an opening in the reference journal.
The only pre-existing stamp we need to relate to journal replay is the
issuer's. The two ghost tables supply the plan and group digest at the
new name. Neither the new stamp nor the new path is a premise. -/
theorem edit_opening (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (checked : Checked s b o) (ctx : Context s b d o c m e reads)
    (hist : External.History (domain s) p m j) (found : Agile.row m (actor s) = some (k,g))
    (plan : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era)
    (head : (heads (refAt s m (target s) (newPrefix s d m))).val =
      historyHead (target s).group (newPrefix s d m))
    (parent : (Stamp.replay (mix s plans) heads j (some (refAt s m (actor s) g))).val =
      c.stamp m.ledger (actor s) g) :
    let l := link s d m k g
    let t := updated s d m g
    External.History (domain s) p t (l :: j) ∧
    ∃ actual, Stamp.Chain (l :: j) heads (some l.child) actual ∧
      (lookup s d 36).stamp = (Stamp.digest (mix s plans) actual).val ∧
      t.ledger.paths (target s).group (target s).id = some (Stamp.facts actual) ∧
      (∀ given, (lookup s d 36).stamp = (Stamp.digest (mix s plans) given).val →
        ¬ Stamp.Bad (mix s plans) actual given →
        t.ledger.paths (target s).group (target s).id = some (Stamp.facts given)) ∧
      (∀ old xs, Stamp.Chain j heads (some old) xs → ¬ Stamp.Bad (mix s plans) xs actual →
        (Stamp.digest (mix s plans) xs).val ≠ (lookup s d 36).stamp) := by
  obtain ⟨k',g',issuer,_,_,dated,_,_⟩ := edit_step image fresh fork sel run data checked ctx
  rw [found] at issuer
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj issuer)
  have step := (Deadline.lands dated).2
  have event := edit_emitted (d := d) found
  rw [ite_eq_right nz] at event
  have post := External.History.next hist step
  rw [event,External.record] at post
  have row : Agile.row (updated s d m g) (target s) =
      some (installed s d,newPrefix s d m) := by
    rw [updated_target]
    change (replacement s d).map (fun a => (a,newPrefix s d m)) = _
    rw [show replacement s d = some (installed s d) from ite_eq_right nz]
    rfl
  obtain ⟨path,paths,route⟩ := External.complete post (target s).group (target s).id _ _ row
  obtain ⟨actual,chain,facts⟩ := Stamp.from_route heads route
  rw [← facts] at paths
  have replay := Stamp.stored (Stamp.consistent (mix s plans) heads post) chain
  obtain ⟨_,src⟩ := ctx.source
  obtain ⟨_,dst⟩ := ctx.dest
  have bind := stamp_bind (l := (updated s d m g).ledger) image fresh fork sel nz ctx.sep run ctx.hash
    ctx.genesis ctx.head (ctx.pre _ _ src) (ctx.pre _ _ dst) found
  have linked := replay_eq (k := k) nz plan head parent
  have eq : (lookup s d 36).stamp = (Stamp.digest (mix s plans) actual).val := by
    rw [← replay]
    exact bind.symm.trans linked.symm
  refine ⟨post,actual,chain,eq,paths,?_,?_⟩
  · intro given same safe
    rw [← Stamp.binding (Fin.ext (eq.symm.trans same)) safe]
    exact paths
  intro oldRef xs oldChain safe equal
  exact Stamp.no_replay hist oldChain step event (Stamp.chain_start chain) safe
    (Fin.ext (equal.trans eq))

theorem edit_journal (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (checked : Checked s b o) (ctx : Context s b d o c m e reads)
    (hist : External.History (domain s) p m j) (found : Agile.row m (actor s) = some (k,g))
    (priorLinks : Linked s c m plans heads j)
    (plan : plans m.ledger.current.base.era.height = c.plan m.ledger.current.base.era)
    (head : keyWord s 68 0 ≠ 0 → (heads (refAt s m (target s) (newPrefix s d m))).val =
      historyHead (target s).group (newPrefix s d m)) :
    let t := updated s d m g
    let journal := External.record j
      (External.emitted (domain s) (External.erase m) (Deadline.plain (action s d m g)))
    External.History (domain s) p t journal ∧
    Linked s (nextCodec s c m k g (replacement s d)) t plans heads journal := by
  obtain ⟨k',g',issuer,_,_,dated,_⟩ := edit_step image fresh fork sel run data checked ctx
  rw [found] at issuer
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj issuer)
  refine ⟨.next hist (Deadline.lands dated).2,?_⟩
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
    obtain ⟨_,src⟩ := ctx.source
    obtain ⟨_,dst⟩ := ctx.dest
    have bind := stamp_bind (l := (updated s d m g).ledger) image fresh fork sel zero ctx.sep run ctx.hash
      ctx.genesis ctx.head (ctx.pre _ _ src) (ctx.pre _ _ dst) found
    rw [ite_eq_right zero]
    refine ⟨?_,replay_eq zero plan (head zero) (priorLinks _ _ _ found).2⟩
    exact fun bad => (edit_live image fresh fork sel zero ctx.sep run).2 (bind.symm.trans bad)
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
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_emitted
#print axioms Blanc.Lift.FlatSafeOwner.Edit.replay_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_replay_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_opening
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_journal
