import FlatV.RegistryConfig
import FlatV.RegistryEdit
import FlatV.RegistryReset
import FlatV.TagRuntime

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {first : Reconcile.Plan}

structure Registry (s : Sevm) (b : Devm) (reads : Agile.Row → Scheme → Prop) : Prop where
  live : era.read (words s b) ≠ 0
  registered : ∀ r v, reads r v → Registered s b (Agile.ident v)

/-- Protect the six descriptor words when the named operation should
leave them alone. Enabling writes the targeted descriptor itself. -/
structure Protect (s : Sevm) (b : Devm) (reads : Agile.Row → Scheme → Prop) : Prop where
  config : cdw s 0 / 2^224 = Config.selector → ∀ r v, reads r v →
    cdw s 228 = 0 ∨ Agile.ident v ≠ Config.targetId s →
    ProfileApart (Agile.ident v) (Config.Untouched s)
  edit : cdw s 0 / 2^224 = Edit.selector → ∀ r v, reads r v →
    ProfileApart (Agile.ident v) (Edit.Untouched s b)
  reset : cdw s 0 / 2^224 = Reset.selector → ∀ r v, reads r v →
    ProfileApart (Agile.ident v) (Reset.Untouched s)
  retire : cdw s 0 / 2^224 = retireSelector → ∀ r v, reads r v →
    ProfileApart (Agile.ident v) (Apart (slotOf s b))

open _root_.Blanc.Lift.Init.Member (Installed frame)

theorem Registry.initial {msg : Msg} {post : Devm} {p : Profile} {pk : Nat}
    (init : Installed msg post p pk reads)
    (dis : Init.Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Init.Frame (frame msg) p pk r v) :
    Registry (frame msg) post reads := by
  refine ⟨?_,fun r v h => Init.registered_at init.stored dis init.reusable (frames r v h) init.registered⟩
  have one : words (frame msg) post 0 = 1 := init.stored.read dis 10 rfl
  simp [era,Field.read,one]

theorem Registry.stable (pre : Registry s b reads) (eq : d.getStor = b.getStor) :
    Registry s d reads := by
  have storage : words s d = words s b := funext (sto_of_stor (congrFun eq) s.currentTarget)
  exact ⟨by rw [storage]; exact pre.live,fun r v read => by
    simpa only [Registered,evmProfile,storage] using pre.registered r v read⟩

theorem Registry.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads) (sep : SeparateAdmission s reads)
    (protect : Protect s b reads) (before : Registry s b reads) (result : All.Result s b d c m e reads) :
    Registry s d reads := by
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      have ctx := checks.configure sel
      have effect := (Config.configure image fresh fork sel run).2.1
      refine ⟨?_,fun r v h => Config.registered image fresh fork sel run ctx h
        (before.registered r v h) (protect.config sel r v h) (fun off => sep sel off r v h)⟩
      simp only [Field.read,era,effect.other 0 (ctx.frames _ _ ctx.cover).era]
      exact before.live
    | edit sel _ _ =>
      have ctx := checks.edit sel
      refine ⟨?_,fun r v h => Edit.registered image fresh fork sel run ctx h
        (before.registered r v h) (protect.edit sel r v h)⟩
      rw [(Edit.edit_head image fresh fork sel ctx.sep run).era_eq]
      exact before.live
    | reset sel =>
      have ctx := checks.reset sel
      obtain ⟨auth,_,_,applied,_⟩ := Reset.reset image fresh fork sel run
      have post := Reset.effect auth applied ctx.sep ctx.blank
      refine ⟨?_,fun r v h => Reset.registered image fresh fork sel run ctx h
        (before.registered r v h) (protect.reset sel r v h) before.live⟩
      change words s d 0 / 1 % 2^64 ≠ 0
      rw [Nat.div_one,post.era]
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) auth.advance)
    | retire sel _ =>
      have ctx := checks.retire sel
      refine ⟨?_,fun r v h => All.retire_registered image fresh fork sel run ctx h
        (before.registered r v h) (protect.retire sel r v h)⟩
      obtain ⟨_,_,step,_⟩ := All.retire_step image fresh fork sel run ctx
      obtain ⟨k,found,_⟩ := Agile.issuer_active step
      obtain ⟨_,cover⟩ := ctx.source.row
      have a := ctx.layout k _ found _ _ cover
      rw [(retire_checked image fresh fork sel run).1.era_eq a.eraSlot]
      exact before.live
  all_goals exact before.stable same

end Blanc.Lift.FlatSafeOwner
