import FlatV.TraceManage

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {first : Reconcile.Plan}

/-- The extra code identities concern keys entering the book and their
authorization: the verifier of each signature that installs a key is
leanSphincs-f at the state its check ran on (`LsfAt`). The grant and the
release are checked at the entry's storage and code; the possession proof
and the acceptance at a state that keeps both. A one-time tree does not give
a proof of possession. -/
structure Management (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) : Prop where
  edit : cdw s 0 / 2^224 = Edit.selector → keyWord s 68 0 ≠ 0 →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      Edit.LsfAt s b (Agile.ident (scheme k.key)) (keyProfile s b c k)) ∧
    (keyWord s 68 128 = 0 → ∀ o, Edit.Alike o b →
      Edit.LsfAt s o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0)))
  reset : cdw s 0 / 2^224 = Reset.selector →
    (∀ k g, Agile.row m (actor s) = some (k,g) →
      Edit.LsfAt s b (Agile.ident (scheme k.key)) (keyProfile s b c k)) ∧
    ∀ u, Reset.Observed b u → Edit.LsfAt s u (cdw s 100) (profileOf c (words s u) (cdw s 100))

abbrev Tracked (s : Sevm) (b : Devm) (first : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (c : Codec) (m : Agile.State) :=
  All.SignedInvariant (Receipt (domain s)) (domain s) first reads (words s b) c m

private theorem editPins (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) {o : Devm} (checked : Edit.Checked s b o)
    (sep : Edit.Separated s b) {u : Scheme} (pins : Management s b c m) {k : Credential} {g : Local.Group}
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = Edit.historyHead)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (dst : RepAt c (words s b) m (Edit.target s) u)
    (found : Agile.row m (actor s) = some (k,g)) (reuse : Agile.kind (scheme k.key) = false)
    (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s) :
    Pins (Receipt (domain s)) (domain s) m (e.signing (Edit.action s d m g))
      (Deadline.plain (Edit.action s d m g)) := by
  by_cases zero : keyWord s 68 0 = 0
  · rw [Edit.plain_action]
    intro key stmt sig need _
    cases need with
    | issue op _ | possess op => simp [Edit.packet,Edit.changeRequest,Edit.replacement,zero] at op
  have pair := pins.edit sel zero
  exact edit image fresh fork sel run data checked sep hash genesis head src dst found reuse bytes
    (fun _ => pair.1 k g found) (fun _ flat => pair.2 flat o checked.alike)

/-- The successful compiled call supplies the historical signatures.
No hypothesis about the truth of a historical signature is needed. -/
theorem advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (before : Tracked s b first reads c m)
    (checks : All.Conditions s b d c m e reads) (pins : Management s b c m) :
    All.Result s b d c m e reads ∧ ∃ c' t, Tracked s d first reads c' t := by
  have result := All.refines image fresh fork data ⟨checks,before.bounded⟩ run
  refine ⟨result,?_⟩
  rcases result with ⟨_,a,r,c',t,decoded,step,post,_,bound⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure =>
      refine ⟨_,_,post,.next before.run step,.next before.history (Deadline.lands step).2 ?_,bound⟩
      intro key stmt sig need _
      cases need
    | retire =>
      refine ⟨_,_,post,.next before.run step,.next before.history (Deadline.lands step).2 ?_,bound⟩
      intro key stmt sig need _
      cases need with
      | issue op _ | possess op => simp [request] at op
    | reset sel =>
      obtain ⟨_,u,obs,bridge⟩ := Reset.reset_bridge image fresh fork sel run data
      have ctx := (checks.reset sel u obs).context
      obtain ⟨k,g,found,old,_⟩ := bridge c m e reads ctx
      have pair := pins.reset sel
      exact ⟨_,_,post,.next before.run step,.next before.history (Deadline.lands step).2
        (reset image fresh fork sel run data found old ctx.hash ctx.genesis (pair.1 k g found) pair.2),bound⟩
    | edit sel =>
      obtain ⟨o,checked⟩ := Edit.edit_checked image fresh fork sel run
      have ctx := checks.edit sel o checked.alike
      obtain ⟨k,g,found,reuse,bytes,actual,rep,_⟩ := Edit.edit_step image fresh fork sel run data checked ctx
      obtain ⟨_,dst⟩ := ctx.dest
      exact ⟨_,_,rep,.next before.run actual,.next before.history (Deadline.lands actual).2
        (editPins image fresh fork sel run data checked ctx.sep pins ctx.hash ctx.genesis ctx.head
          (ctx.pre _ _ (ctx.issuer k g found)) (ctx.pre _ _ dst) found reuse bytes),
        before.bounded.edit image fresh fork sel ctx.sep run g⟩
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    exact ⟨c,m,eq.symm ▸ before.rep,before.run,before.history,before.bounded⟩

end Blanc.Lift.FlatSafeOwner.Signed
