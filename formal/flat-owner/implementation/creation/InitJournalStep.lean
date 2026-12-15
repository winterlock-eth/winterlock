import FlatV.InitJournal

namespace Blanc.Lift.FlatSafeOwner.Journal
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {plans : Nat → Nat} {heads : Stamp.Heads}
  {j : External.Journal} {first : Reconcile.Plan}

/-- Only a newly introduced plan or prefix needs an entry in the selected
tables. Deletion, configuration and group retirement need no new entries. -/
inductive Selected (s : Sevm) (d : Devm) (m : Agile.State) (plans : Nat → Nat)
    (heads : Stamp.Heads) : Prop
  | configure (sel : cdw s 0 / 2^224 = Config.selector)
  | retire (sel : cdw s 0 / 2^224 = retireSelector)
  | edit (sel : cdw s 0 / 2^224 = Edit.selector)
      (head : keyWord s 68 0 ≠ 0 →
        (heads (Edit.refAt s m (Edit.target s) (Edit.newPrefix s d m))).val =
          Edit.historyHead (Edit.target s).group (Edit.newPrefix s d m))
  | reset (sel : cdw s 0 / 2^224 = Reset.selector)
      (plan : plans (cdw s 36) = Reset.planHash s)
      (head : (heads (External.origin (domain s) (Reset.plan s))).val =
        Edit.historyHead (Reset.heir s).group (Reset.newGroup s))

def oldStamp (s : Sevm) (plans : Nat → Nat) (heads : Stamp.Heads) (j : External.Journal)
    (l : External.Link) := (Stamp.replay (Edit.mix s plans) heads j l.parent).val

def newStamp (s : Sevm) (plans : Nat → Nat) (heads : Stamp.Heads) (j : External.Journal)
    (l : External.Link) := (Stamp.replay (Edit.mix s plans) heads (l :: j) (some l.child)).val

def editEvents (s : Sevm) (d : Devm) (k : Credential) (plans : Nat → Nat)
    (heads : Stamp.Heads) (j : External.Journal) (l : External.Link) :=
  let dest := rowId ⟨l.child.group,l.child.id⟩
  let ctx := Edit.contextHash (domainWord s (plans l.child.era)) dest
    (heads l.child).val l.child.epoch l.child.index
  let stamp := Nat.toB256 (newStamp s plans heads j l)
  [Edit.installedLog s stamp (Nat.toB256 (oldStamp s plans heads j l))
    (Nat.toB256 ctx) (Nat.toB256 (Edit.factHash 1 (Agile.ident (scheme k.key))))
    (Nat.toB256 (Edit.possessionFact (Edit.installed s d))),
   Edit.writtenLog s (Nat.toB256 dest) stamp (toU8 (Edit.keyBytes (Edit.replacement s d)))]

/-- Every registration batch carries the replayed predecessor and successor.
The other batches have exactly one event and no journal link. -/
inductive Batch (s : Sevm) (b d : Devm) (m : Agile.State) (plans : Nat → Nat)
    (heads : Stamp.Heads) (j : External.Journal) : Option External.Link → List Log → Prop
  | configure (sel : cdw s 0 / 2^224 = Config.selector) : Batch s b d m plans heads j none [Config.configuredLog s (Config.targetId s)]
  | retire (sel : cdw s 0 / 2^224 = retireSelector) : Batch s b d m plans heads j none
      [groupRetiredLog s (cdw s 36) (epochOf s b (slotOf s b) + 1)]
  | delete (sel : cdw s 0 / 2^224 = Edit.selector) (zero : keyWord s 68 0 = 0) :
      Batch s b d m plans heads j none [Edit.deletedLog s]
  | edit (sel : cdw s 0 / 2^224 = Edit.selector) (nz : keyWord s 68 0 ≠ 0)
      {k : Credential} {g : Local.Group} (found : Agile.row m (actor s) = some (k,g)) :
      Batch s b d m plans heads j (some (Edit.link s d m k g))
        (editEvents s d k plans heads j (Edit.link s d m k g))
  | reset (sel : cdw s 0 / 2^224 = Reset.selector)
      {k : Credential} {g : Local.Group} (found : Agile.row m (actor s) = some (k,g)) :
      Batch s b d m plans heads j (some (Reset.link s m k g))
        (Reset.resetEvents s (oldStamp s plans heads j (Reset.link s m k g))
          (newStamp s plans heads j (Reset.link s m k g)) (Edit.factHash 3 (Agile.ident (scheme k.key))))

def Result (s : Sevm) (b d : Devm) (first : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (m : Agile.State) (e : Agile.Env) (plans : Nat → Nat) (heads : Stamp.Heads)
    (j : External.Journal) (w : Flat.Storage.Words) (before after : List Log) : Prop :=
  ∃ a r t c' logs, Agile.step e (domain s) m a r = some t ∧
    after = before ++ logs ∧
    let l := External.emitted (domain s) (External.erase m) a
    Batch s b d m plans heads j l logs ∧
    Invariant s first reads w c' t plans heads (External.record j l)

theorem advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (prior : Invariant s first reads (words s b) c m plans heads j)
    (checks : All.Conditions s b d c m e reads) (selected : Selected s d m plans heads) :
    Result s b d first reads m e plans heads j (words s d) b.logs d.logs := by
  cases selected with
  | configure sel =>
    obtain ⟨_,_,_,_,_,step,post,_⟩ := Config.configure_bridge image fresh fork sel run (checks.configure sel)
    obtain ⟨_,_,_,logs⟩ := Config.configure_logged image fresh fork sel run
    exact ⟨_,_,_,c,_,step,logs,.configure sel,
      ⟨post,.next prior.model.history step,prior.model.bounded.configure s⟩,
      .next prior.history step,prior.linked,prior.current,prior.stable⟩
  | retire sel =>
    obtain ⟨_,_,step,post,_⟩ := All.retire_step image fresh fork sel run (checks.retire sel)
    obtain ⟨_,_,logs⟩ := retire_logged image fresh fork sel run
    have era := (Reconcile.edit_ok (Agile.core_edit step)).2.1
    refine ⟨_,_,_,c,_,step,logs,.retire sel,
      ⟨post,.next prior.model.history step,prior.model.bounded.retire step⟩,
      .next prior.history step,retire_linked prior step,?_,prior.stable⟩
    rw [era]
    exact prior.current
  | reset sel plan head =>
    have ctx := checks.reset sel
    obtain ⟨k,g,found,_,step,post,_⟩ := Reset.reset_bridge image fresh fork sel run ctx
    obtain ⟨event,_,_,logs⟩ := Reset.reset_replay_logs image fresh fork sel run ctx found plan head
      (prior.linked _ _ _ found).2
    obtain ⟨history,linked⟩ := Reset.reset_journal image fresh fork sel run ctx prior.history found
      prior.linked plan head
    refine ⟨_,_,_,Reset.nextCodec s b c,_,step,logs,?_⟩
    dsimp only
    rw [event]
    exact ⟨.reset sel found,⟨post,.next prior.model.history step,All.Bounded.reset s m⟩,
      history,linked,plan.trans (Reset.nextCodec_plan s b c).symm,fun _ _ _ _ => rfl⟩
  | edit sel head =>
    have ctx := checks.edit sel
    obtain ⟨k,g,found,_,_,step,post,_⟩ := Edit.edit_bridge image fresh fork sel run ctx
    obtain ⟨history,linked⟩ := Edit.edit_journal image fresh fork sel run ctx prior.history found
      prior.linked prior.current head
    have installed : ∃ logs, d.logs = b.logs ++ logs ∧
        Batch s b d m plans heads j
          (External.emitted (domain s) (External.erase m) (Edit.action s d m g)) logs := by
      by_cases zero : keyWord s 68 0 = 0
      · rw [Edit.edit_emitted found,ite_eq_left zero]
        exact ⟨_,Edit.edit_delete_logs image fresh fork sel zero run,.delete sel zero⟩
      obtain ⟨_,dst⟩ := ctx.dest
      have old := Edit.prior ctx.hash ctx.head (ctx.pre _ _ (ctx.issuer k g found))
        (ctx.pre _ _ dst) found
      obtain ⟨event,logs⟩ := Edit.edit_replay_logs image fresh fork sel zero ctx.sep run old ctx.head
        found prior.current (head zero) (prior.linked _ _ _ found).2
      rw [event]
      exact ⟨_,logs,.edit sel zero found⟩
    obtain ⟨_,logs,batch⟩ := installed
    exact ⟨_,_,_,Edit.nextCodec s c m k g (Edit.replacement s d),_,step,logs,batch,
      ⟨post,.next prior.model.history step,prior.model.bounded.edit image fresh fork sel ctx.sep.apart run g⟩,
      history,linked,prior.current,fun _ _ _ _ => rfl⟩

end Blanc.Lift.FlatSafeOwner.Journal
