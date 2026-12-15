import FlatV.TraceManage

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {first : Reconcile.Plan}

/-- The extra code identities concern keys entering the book and their
authorization. A one-time tree does not give a proof of possession. -/
structure Management (s : Sevm) (b : Devm) : Prop where
  edit : cdw s 0 / 2^224 = Edit.selector → keyWord s 68 0 ≠ 0 →
    Pinned s b (Edit.issuerKey s b).id ∧
    (oneTimeByte s b (keyWord s 68 0) = 0 → Pinned s b (Edit.proposedKey s).id)
  reset : cdw s 0 / 2^224 = Reset.selector →
    Pinned s b (Edit.issuerKey s b).id ∧ Pinned s b (Reset.rootKey s).id

abbrev Tracked (s : Sevm) (b : Devm) (first : Reconcile.Plan) (reads : Agile.Row → Scheme → Prop)
    (c : Codec) (m : Agile.State) :=
  All.SignedInvariant (Receipt (domain s)) (domain s) first reads (words s b) c m

private theorem editPins (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Edit.selector) (apart : Edit.Apart s)
    (run : Exec 0 s b (.ok d)) (pins : Management s b) {k : Credential} {g : Local.Group}
    (found : Agile.row m (actor s) = some (k,g))
    (old : Edit.Prior s b c m k g) (reuse : Agile.kind (scheme k.key) = false)
    (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s) :
    Pins (Receipt (domain s)) (domain s) m e (Edit.action s d m g) := by
  by_cases zero : keyWord s 68 0 = 0
  · intro key stmt sig need _
    cases need with
    | issue op _ | possess op => simp [Edit.packet,Edit.changeRequest,Edit.replacement,zero] at op
  have pair := pins.edit sel zero
  exact edit image fresh fork sel apart run found old reuse bytes pair.1 (fun _ => pair.2)

/-- The successful compiled call supplies the historical signatures.
No hypothesis about the truth of a historical signature is needed. -/
theorem advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (before : Tracked s b first reads c m)
    (checks : All.Conditions s b d c m e reads) (pins : Management s b) :
    All.Result s b d c m e reads ∧ ∃ c' t, Tracked s d first reads c' t := by
  have result := All.refines image fresh fork ⟨checks,before.bounded⟩ run
  refine ⟨result,?_⟩
  rcases result with ⟨_,a,r,c',t,decoded,step,post,_,bound⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure =>
      refine ⟨_,_,post,.next before.history step ?_,bound⟩
      intro key stmt sig need _
      cases need
    | retire =>
      refine ⟨_,_,post,.next before.history step ?_,bound⟩
      intro key stmt sig need _
      cases need with
      | issue op _ | possess op => simp [request] at op
    | reset sel =>
      obtain ⟨_,_,found,old,_⟩ := Reset.reset_bridge image fresh fork sel run (checks.reset sel)
      have pair := pins.reset sel
      exact ⟨_,_,post,.next before.history step
        (reset image fresh fork sel run found old pair.1 pair.2),bound⟩
    | edit sel _ _ =>
      have ctx := checks.edit sel
      obtain ⟨k,g,found,reuse,bytes,actual,rep,_⟩ := Edit.edit_bridge image fresh fork sel run ctx
      obtain ⟨_,dst⟩ := ctx.dest
      have old := Edit.prior ctx.hash ctx.head (ctx.pre _ _ (ctx.issuer k g found)) (ctx.pre _ _ dst) found
      exact ⟨_,_,rep,.next before.history actual
        (editPins image fresh fork sel ctx.sep.apart run pins found old reuse bytes),
        before.bounded.edit image fresh fork sel ctx.sep.apart run g⟩
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    exact ⟨c,m,eq.symm ▸ before.rep,before.history,before.bounded⟩

end Blanc.Lift.FlatSafeOwner.Signed
