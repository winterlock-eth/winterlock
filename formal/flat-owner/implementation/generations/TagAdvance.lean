import FlatV.TagCoverage
import FlatV.TagRetire
import FlatV.TagReset
import FlatV.TagConfig
import FlatV.TagEdit

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {first : Reconcile.Plan}

theorem Watched.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads) (sep : SeparateAdmission s reads)
    (before : Watched reads (words s b)) (result : All.Result s b d c m e reads) :
    Watched reads (words s d) := by
  intro r v read c' hash
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      have ctx := checks.configure sel
      exact (Config.tags image fresh fork sel run ctx read (before _ _ read c ctx.hash)
        (fun zero => sep sel zero r v read)).transport (hash.trans ctx.hash.symm)
    | edit sel found _ =>
      have ctx := checks.edit sel
      exact (Edit.tags image fresh fork sel run ctx found read
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
    | reset sel =>
      have ctx := checks.reset sel
      exact (Reset.tags image fresh fork sel run ctx read
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
    | retire sel =>
      have ctx := checks.retire sel
      exact (All.retire_tags image fresh fork sel run ctx read
        (before _ _ read c ctx.hash)).transport (hash.trans ctx.hash.symm)
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact before _ _ read c' hash

/-- The caller may use all three historical bounds to construct the
selected method's conditions. On success the next call has them too. -/
theorem Watched.advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (before : Signed.Tracked s b first reads c m) (watched : Watched reads (words s b))
    (checks : All.Invariant (domain s) first reads (words s b) c m → Watched reads (words s b) →
      All.Conditions s b d c m e reads) (pins : Signed.Management s b) (sep : SeparateAdmission s reads) :
    All.Result s b d c m e reads ∧ Watched reads (words s d) ∧
      ∃ c' t, Signed.Tracked s d first reads c' t := by
  have ctx := checks before.invariant watched
  obtain ⟨result,after⟩ := Signed.advance image fresh fork run before ctx pins
  exact ⟨result,watched.post image fresh fork run ctx sep result,after⟩

end Blanc.Lift.FlatSafeOwner
