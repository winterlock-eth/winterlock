import FlatV.RegistryConfig
import FlatV.RegistryEdit
import FlatV.RegistryReset
import FlatV.TagRuntime

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {first : Reconcile.Plan}

/-- Every read profile ID with a nonzero admission names its exact stored or built-in profile.
(The era is at least one in every state, so the old `live` field is gone.) -/
structure Registry (s : Sevm) (b : Devm) (reads : Agile.Row → Scheme → Prop) : Prop where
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

theorem Registry.initial {msg : Msg} {post : Devm} {pk : Nat}
    (init : Installed msg post pk) (away : ∀ r q, reads r q → _root_.Blanc.Lift.Init.Member.Away r q) :
    Registry (frame msg) post reads :=
  ⟨fun r v h => Init.registered_at init.stored (by simpa only [Nat.add_zero, Flat.Storage.status] using (away r v h).status)⟩

theorem Registry.stable (pre : Registry s b reads) (eq : d.getStor = b.getStor) :
    Registry s d reads := by
  have storage : words s d = words s b := funext (sto_of_stor (congrFun eq) s.currentTarget)
  exact ⟨fun r v read => by simpa only [Registered,storage] using pre.registered r v read⟩

theorem Registry.post (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data.length < 2^256) (run : Exec 0 s b (.ok d))
    (checks : All.Conditions s b d c m e reads)
    (protect : Protect s b reads) (before : Registry s b reads) (result : All.Result s b d c m e reads) :
    Registry s d reads := by
  rcases result with ⟨_,_,_,_,_,decoded,_⟩ | ⟨_,same,_⟩ | ⟨_,same⟩
  · cases decoded with
    | configure sel =>
      obtain ⟨_,_,i,j,u,st,kept,_⟩ := Config.configure_bridge image fresh fork sel run data
      have ctx := checks.configure sel i j u st kept
      exact ⟨fun r v h => Config.registered image fresh fork sel run ctx.hash (ctx.frames r v h) ctx.sep
        (before.registered r v h) (protect.config sel r v h)⟩
    | edit sel =>
      obtain ⟨o,alike,_⟩ := Edit.edit_bridge image fresh fork sel run data
      have ctx := checks.edit sel o alike
      exact ⟨fun r v h => Edit.registered image fresh fork sel run ctx.sep (ctx.frames r v h)
        (before.registered r v h) (protect.edit sel r v h)⟩
    | reset sel =>
      obtain ⟨_,u,obs,_⟩ := Reset.reset_bridge image fresh fork sel run data
      have ctx := (checks.reset sel u obs).context
      exact ⟨fun r v h => Reset.registered image fresh fork sel run ctx h
        (before.registered r v h) (protect.reset sel r v h)⟩
    | retire sel =>
      have ctx := checks.retire sel
      obtain ⟨_,lookup⟩ := All.retire_lookup image fresh fork sel run data ctx
      exact ⟨fun r v h => All.retire_registered image fresh fork sel run (lookup r v h)
        (before.registered r v h) (protect.retire sel r v h)⟩
  all_goals exact before.stable same

end Blanc.Lift.FlatSafeOwner
