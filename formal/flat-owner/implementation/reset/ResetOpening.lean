import FlatV.ResetBridge
import FlatV.EditJournal

/-! A reset has one parent in the old era, even if its successor uses
the same row number. Only the new manager remains live. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}
  {plans : Nat → Nat} {heads : Stamp.Heads} {j : External.Journal} {p : Reconcile.Plan}

def link (s : Sevm) (m : Agile.State) (k : Credential) (g : Local.Group) : External.Link :=
  ⟨External.origin (domain s) (plan s),some (Edit.refAt s m (actor s) g),
    [(.release,scheme k.key),(.acceptance,scheme (plan s).key)]⟩

/-- The four events of a reset with the given predecessor stamp, new stamp and
release fact. -/
def resetEvents (s : Sevm) (prior stamp authority : Nat) : List Log :=
  beginEvents s ++
    [Edit.installedLog s (Nat.toB256 stamp) (Nat.toB256 prior) (Nat.toB256 (firstContext s))
      (Nat.toB256 authority) (Nat.toB256 (Edit.factHash 4 (cdw s 100))),
     Edit.writtenLog s (Nat.toB256 (cdw s 68)) (Nat.toB256 stamp) (toU8 (Edit.fieldBytes (rootFields s)))]

theorem resetLogs_eq (s : Sevm) (b : Devm) :
    resetLogs s b = resetEvents s (rowView s b (cdw s 4)).stamp (newStamp s b)
      (Edit.factHash 3 (rowView s b (cdw s 4)).id) := rfl

theorem reset_emitted (found : Agile.row m (actor s) = some (k,g)) :
    External.emitted (domain s) (External.erase m) (Deadline.plain (action s m)) = some (link s m k g) := by
  unfold Agile.row at found
  simp only [action,Deadline.plain,consent,External.emitted,External.issue,External.erase,found,
    Option.map_some,link,Edit.refAt]

theorem replay_eq (profile : (rowView s b (cdw s 4)).id = Agile.ident (scheme k.key))
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s))
    (prior : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      (rowView s b (cdw s 4)).stamp) :
    (Stamp.replay (Edit.mix s plans) heads (link s m k g :: j)
      (some (External.origin (domain s) (plan s)))).val = newStamp s b := by
  change (Stamp.update _ _ (Stamp.replay (Edit.mix s plans) heads j) (link s m k g)
      (some (External.origin (domain s) (plan s)))).val = _
  simp only [Stamp.update,Stamp.item,link,↓reduceIte,Edit.mix,head,prior,newStamp,profile,first_head]
  have id : rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 := rowId_heir s
  simp only [External.origin,plan,id,ph,firstContext]
  rfl

/-- Both event topics come from replay. The prior table need only agree
at the old issuer. The new references use the specified plan and head. -/
theorem reset_replay_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (sep : Separated s)
    (blank : ∀ i, i < 2 → sto b s.currentTarget (rootHead s+i) = 0)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) {v : Scheme}
    (src : RepAt c (words s b) m (actor s) v)
    (found : Agile.row m (actor s) = some (k,g))
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s))
    (parent : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      c.stamp m.ledger (actor s) g) :
    let l := link s m k g
    let prior := (Stamp.replay (Edit.mix s plans) heads j l.parent).val
    let stamp := (Stamp.replay (Edit.mix s plans) heads (l :: j) (some l.child)).val
    External.emitted (domain s) (External.erase m) (Deadline.plain (action s m)) = some l ∧
    stamp = newStamp s b ∧ stamp ≠ 0 ∧
    d.logs = b.logs ++ resetEvents s prior stamp (Edit.factHash 3 (Agile.ident (scheme k.key))) := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have post := effect auth applied sep blank
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl auth.signer
  dsimp only at corr
  simp only [src.credential,found,Option.map_some] at corr
  obtain ⟨id,_,stamp,_,_⟩ := corr
  have prior : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      (rowView s b (cdw s 4)).stamp := parent.trans stamp.symm
  have value := replay_eq id ph head prior
  refine ⟨reset_emitted found,value,?_,?_⟩
  · exact fun zero => post.stamp (value.symm.trans zero)
  unfold link at value
  simp only [link,value,prior,← id]
  exact post.logs

/-- `reset_bridge` for a given acceptance witness `x` (the state `x.row` the acceptance
check ran on). -/
theorem reset_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (x : Acceptance s b)
    (ctx : Context s b x.row c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m) (heir s) = some (next s m) ∧
      Rep (nextCodec s b c) reads (words s d) (next s m) ∧
      Agile.manager (oracle e s m) (next s m) (heir s) = true := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  obtain ⟨k,g,found,sign,result,manager⟩ := grant fork auth x ctx.hash ctx.genesis ctx.genesisHead ctx.pre
    ctx.source ctx.target ctx.history data ctx.envRelease ctx.envAccept ctx.sound
  have post := effect auth applied ctx.sep ctx.blank
  refine ⟨k,g,found,sign,result,?_,manager⟩
  intro r v read
  exact preserve_reset ctx.hash ctx.heads auth post (ctx.pre r v read) (ctx.frames r v read)

/-- The journal after a reset: one new link from the old issuer to the successor's
origin, and the successor's stored stamp is its replay. `x` is the acceptance witness
of the run (`acceptance` of `Authorized`), and the context is stated at its state. -/
theorem reset_journal (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (x : Acceptance s b)
    (ctx : Context s b x.row c m e reads)
    (hist : External.History (domain s) p m j) (found : Agile.row m (actor s) = some (k,g))
    (priorLinks : Edit.Linked s c m plans heads j)
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s)) :
    External.History (domain s) p (next s m) (link s m k g :: j) ∧
    Edit.Linked s (nextCodec s b c) (next s m) plans heads (link s m k g :: j) := by
  obtain ⟨_,_,_,_,step,_⟩ := reset_step image fresh fork sel run data x ctx
  obtain ⟨event,value,nz,_⟩ := reset_replay_logs image fresh fork sel run ctx.sep ctx.blank ctx.hash
    ctx.genesis (ctx.pre _ _ ctx.target) found ph head (priorLinks _ _ _ found).2
  have history := External.History.next hist (Deadline.lands step).2
  rw [event,External.record] at history
  refine ⟨history,?_⟩
  intro r a h live
  rw [next_row] at live
  split at live
  · rename_i same
    subst r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj live)
    exact ⟨fun zero => nz (value.trans zero),value⟩
  contradiction

end Blanc.Lift.FlatSafeOwner.Reset
