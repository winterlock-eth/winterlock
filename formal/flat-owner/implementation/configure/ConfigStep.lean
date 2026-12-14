import FlatV.ConfigManager
import FlatV.ConfigSwitch
import FlatV.ConfigGrant

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure Checks (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  pre : Rep c reads (words s b) m
  history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m
  source : InspectionContext s b c e m reads (actor s)
  hint : InspectionContext s d c e (next s m) reads (survivor s)
  cover : reads (actor s) (target s)
  env : TargetEnvironment s b e
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Edit.SoundFor s b e k (modelDigest s c m g) (.configure (domain s) (order s m g))

theorem step (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (effect : Effect s b d)
    (sur : Manager s d (Nat.toB256 (cdw s 292))) (ctx : Checks s b d c m e reads)
    (post : Rep c reads (words s d) (next s m)) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Agile.kind (scheme k.key) = false ∧
      modelDigest s c m g = configHash s (words s b) (targetId s) ∧
      Agile.step e (domain s) m (action s m g) (survivor s) = some (next s m) ∧
      Agile.manager e (next s m) (survivor s) = true := by
  obtain ⟨_,history⟩ := ctx.history
  have canon := canonical_reachable history
  obtain ⟨mgr,k,g,found,reuse⟩ := manager (r := actor s) fork ctx.hash
    (by rw [rowId_actor]; exact auth.signer) (by rw [rowId_actor]; rfl)
    ctx.pre (canon _) ctx.source (by rw [rowId_actor]; exact auth.manager)
  have survived := (manager (r := survivor s) fork ctx.hash
    (by rw [rowId_survivor]; exact auth.hint) (by rw [rowId_survivor]; rfl)
    post (canon _) ctx.hint (by rw [rowId_survivor]; exact sur)).1
  obtain ⟨can,present⟩ := permittedSwitch ctx.hash auth effect (ctx.pre _ _ ctx.cover) ctx.env
  obtain ⟨digest,verify⟩ := grant ctx.hash auth (ctx.pre _ _ (ctx.source.profile k g found))
    found reuse (ctx.sound k g found reuse)
  have permitted : Agile.permitted e (domain s) m (order s m g) (Edit.bytesAt s 260) = true := by
    simp only [Agile.permitted,order,found,Option.any_some,mgr,can,present]
    simpa [order] using verify
  refine ⟨k,g,found,reuse,digest,?_,survived⟩
  have candidate : Agile.candidate e (domain s) m (action s m g) = some (next s m) := by
    rw [action,Agile.candidate,ite_eq_left permitted]
    rfl
  rw [Agile.step,candidate]
  simp [Option.filter,survived]

end Blanc.Lift.FlatSafeOwner.Config
