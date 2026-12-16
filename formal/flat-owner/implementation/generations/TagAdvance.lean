import FlatV.TagCoverage
import FlatV.TagRetire
import FlatV.TagReset
import FlatV.TagConfig
import FlatV.TagEdit
import FlatV.TraceAdvance

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {first : Reconcile.Plan}

/-- The retirement's per-lookup layout (`Lookup`) for a read, from the issuer the step used. -/
theorem All.retire_lookup (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256) (ctx : All.RetireContext s b d c m e reads) :
    ∃ g, ∀ r v, reads r v → Lookup s b c m g r v := by
  obtain ⟨_,_,step,_⟩ := All.retire_step image fresh fork sel run data ctx
  obtain ⟨_,k,found,_⟩ := Deadline.issuer_active step
  exact ⟨_,ctx.layout k _ found⟩

theorem Watched.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads)
    (before : Watched reads (words s b)) (result : All.Result s b d c m e reads) :
    Watched reads (words s d) := by
  intro r v read c' hash
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      obtain ⟨_,_,i,j,u,st,kept,_⟩ := Config.configure_bridge image fresh fork sel run data
      have ctx := checks.configure sel i j u st kept
      exact (Config.tags image fresh fork sel run ctx.hash (ctx.frames r v read) ctx.sep
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
    | edit sel =>
      obtain ⟨o,alike,_⟩ := Edit.edit_bridge image fresh fork sel run data
      have ctx := checks.edit sel o alike
      exact (Edit.tags image fresh fork sel run ctx.hash ctx.sep (ctx.frames r v read)
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
    | reset sel =>
      obtain ⟨_,u,obs,_⟩ := Reset.reset_bridge image fresh fork sel run data
      have ctx := (checks.reset sel u obs).context
      exact (Reset.tags image fresh fork sel run ctx read
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
    | retire sel =>
      have ctx := checks.retire sel
      obtain ⟨g,lookup⟩ := All.retire_lookup image fresh fork sel run data ctx
      exact (All.retire_tags image fresh fork sel run (lookup r v read)
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact before _ _ read c' hash

/-- The caller may use all three historical bounds to construct the
selected method's conditions. On success the next call has them too. -/
theorem Watched.advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (before : Signed.Tracked s b first reads c m) (watched : Watched reads (words s b))
    (checks : All.Invariant (domain s) first reads (words s b) c m → Watched reads (words s b) →
      All.Conditions s b d c m e reads) (pins : Signed.Management s b c m) :
    All.Result s b d c m e reads ∧ Watched reads (words s d) ∧
      ∃ c' t, Signed.Tracked s d first reads c' t := by
  have ctx := checks before.invariant watched
  obtain ⟨result,after⟩ := Signed.advance image fresh fork data run before ctx pins
  exact ⟨result,watched.post image fresh fork data run ctx result,after⟩

end Blanc.Lift.FlatSafeOwner
