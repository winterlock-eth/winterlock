import FlatV.TagAdvance

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {w w' : Flat.Storage.Words}

/-- Layout assumptions are needed only for later eras. A reset is free to
write the group it is initializing. -/
structure FutureLayout (s : Sevm) (b : Devm) (heads : Nat → Nat → Prop) : Prop where
  config : cdw s 0 / 2^224 = Config.selector → Away heads (eraOf (words s b)) (Config.Untouched s)
  edit : cdw s 0 / 2^224 = Edit.selector → Away heads (eraOf (words s b)) (Edit.Untouched s b)
  reset : cdw s 0 / 2^224 = Reset.selector → Away heads (cdw s 36) (Reset.Untouched s)
  retire : cdw s 0 / 2^224 = retireSelector → Away heads (eraOf (words s b)) (Apart (slotOf s b))

theorem Future.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads) (sep : FutureLayout s b heads)
    (before : Future heads (words s b)) (result : All.Result s b d c m e reads) :
    Future heads (words s d) := by
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      obtain ⟨_,effect,i,j,u,st,kept,_⟩ := Config.configure_bridge image fresh fork sel run data
      have ctx := checks.configure sel i j u st kept
      have z := effect.other 0 (ctx.frames _ _ ctx.cover).era
      have gen : eraOf (words s d) = eraOf (words s b) := by
        unfold eraOf
        rw [show era.read (words s d) = era.read (words s b) by simp only [Field.read,era,z]]
      exact before.keep gen.ge (by rw [gen]; exact sep.config sel) effect.other
    | edit sel =>
      obtain ⟨o,alike,_⟩ := Edit.edit_bridge image fresh fork sel run data
      have ctx := checks.edit sel o alike
      have effect := Edit.edit_head image fresh fork sel ctx.sep run
      have gen : eraOf (words s d) = eraOf (words s b) := by
        rw [eraOf_words,eraOf_words,effect.era_eq]
      exact before.keep gen.ge (by rw [gen]; exact sep.edit sel) effect.frame
    | reset sel =>
      obtain ⟨_,u,obs,_⟩ := Reset.reset_bridge image fresh fork sel run data
      have ctx := checks.reset sel u obs
      obtain ⟨auth,_,_,applied,_⟩ := Reset.reset image fresh fork sel run
      have post := Reset.effect auth applied ctx.sep ctx.blank
      obtain ⟨_,gen,advance⟩ := Reset.era_after auth post
      exact before.keep (by rw [gen]; exact advance.le) (by rw [gen]; exact sep.reset sel) post.other
    | retire sel =>
      have ctx := checks.retire sel
      obtain ⟨_,lookup⟩ := All.retire_lookup image fresh fork sel run data ctx
      obtain ⟨_,cover⟩ := ctx.source.row
      have a := lookup _ _ cover
      have call := (retire_checked image fresh fork sel run).1
      have gen := call.era_eq a.eraSlot
      exact before.keep gen.ge (by rw [gen]; exact sep.retire sel) (fun i (h : Apart (slotOf s b) i) => call.writes.other i h.1 h.2)
  all_goals
    have eq : words s d = words s b := funext (sto_of_stor (congrFun same) s.currentTarget)
    rw [eq]
    exact before
end Blanc.Lift.FlatSafeOwner
