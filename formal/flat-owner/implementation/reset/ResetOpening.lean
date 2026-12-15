import FlatV.ResetBridge
import FlatV.EditJournal

/-! A reset has one parent in the old era, even if its successor uses
the same row number. Only the new manager remains live. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}
  {plans : Nat → Nat} {heads : Stamp.Heads} {j : External.Journal} {p : Reconcile.Plan}

def link (s : Sevm) (m : Agile.State) (k : Credential) (g : Local.Group) : External.Link :=
  ⟨External.origin (domain s) (plan s),some (Edit.refAt s m (actor s) g),
    [(.release,scheme k.key),(.acceptance,scheme (plan s).key)]⟩

theorem reset_emitted (found : Agile.row m (actor s) = some (k,g)) :
    External.emitted (domain s) (External.erase m) (action s m) = some (link s m k g) := by
  unfold Agile.row at found
  simp only [action,consent,External.emitted,External.issue,External.erase,found,
    Option.map_some,link,Edit.refAt]

theorem replay_eq (profile : (Edit.issuerKey s b).id = Agile.ident (scheme k.key))
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s))
    (prior : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      (Edit.lookup s b 4).stamp) :
    (Stamp.replay (Edit.mix s plans) heads (link s m k g :: j)
      (some (External.origin (domain s) (plan s)))).val = newStamp s b := by
  change (Stamp.update _ _ (Stamp.replay (Edit.mix s plans) heads j) (link s m k g)
      (some (External.origin (domain s) (plan s)))).val = _
  simp only [Stamp.update,Stamp.item,link,↓reduceIte,Edit.mix,head,prior,newStamp,releaseFact,profile]
  have id : rowId ⟨(heir s).group,(heir s).id⟩ = cdw s 68 := rowId_heir s
  simp only [External.origin,plan,id,ph]
  rfl

/-- Both event topics come from replay. The prior table need only agree
at the old issuer. The new references use the specified plan and head. -/
theorem reset_replay_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b c m e reads)
    (found : Agile.row m (actor s) = some (k,g))
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s))
    (parent : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      c.stamp m.ledger (actor s) g) :
    let l := link s m k g
    let prior := (Stamp.replay (Edit.mix s plans) heads j l.parent).val
    let stamp := (Stamp.replay (Edit.mix s plans) heads (l :: j) (some l.child)).val
    External.emitted (domain s) (External.erase m) (action s m) = some l ∧
    stamp = newStamp s b ∧ stamp ≠ 0 ∧
    d.logs = b.logs ++ resetEvents s prior stamp (Edit.factHash 3 (Agile.ident (scheme k.key))) := by
  obtain ⟨auth,_,_,applied,_⟩ := reset image fresh fork sel run
  have post := effect auth applied ctx.sep ctx.blank
  have corr := row_corresponds (s := s) (b := b) ctx.hash (rowId_actor s) rfl
  simp only [(ctx.pre _ _ ctx.target).credential,found,Option.map_some] at corr
  obtain ⟨id,_,stamp,_,_⟩ := corr
  have profile : (Edit.issuerKey s b).id = Agile.ident (scheme k.key) := id
  have prior : (Stamp.replay (Edit.mix s plans) heads j (some (Edit.refAt s m (actor s) g))).val =
      (Edit.lookup s b 4).stamp := parent.trans stamp.symm
  have value := replay_eq profile ph head prior
  refine ⟨reset_emitted found,value,?_,?_⟩
  · exact fun zero => post.stamp (value.symm.trans zero)
  unfold link at value
  simp only [link,value,prior,← profile]
  exact post.logs

theorem reset_journal (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (ctx : Context s b c m e reads)
    (hist : External.History (domain s) p m j) (found : Agile.row m (actor s) = some (k,g))
    (priorLinks : Edit.Linked s c m plans heads j)
    (ph : plans (cdw s 36) = planHash s)
    (head : (heads (External.origin (domain s) (plan s))).val =
      Edit.historyHead (heir s).group (newGroup s)) :
    External.History (domain s) p (next s m) (link s m k g :: j) ∧
    Edit.Linked s (nextCodec s b c) (next s m) plans heads (link s m k g :: j) := by
  obtain ⟨_,_,_,_,step,_⟩ := reset_bridge image fresh fork sel run ctx
  obtain ⟨event,value,nz,_⟩ := reset_replay_logs image fresh fork sel run ctx found ph head
    (priorLinks _ _ _ found).2
  have history := External.History.next hist step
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
