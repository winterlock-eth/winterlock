import FlatV.ResetSigner
import FlatV.ResetStep

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop}

structure Checks (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  hash : c.slot = mapSlot
  head : c.head = Edit.historyHead
  pre : Rep c reads (words s b) m
  history : ∃ p, Agile.Run (domain s) (Agile.initial p) m
  source : ∀ k g, Agile.row m (actor s) = some (k,g) →
    reads (actor s) (scheme k.key) ∧ Edit.Interprets s b e (scheme k.key)
  target : reads (actor s) (scheme (plan s).key)
  env : Edit.Interprets s b e (scheme (plan s).key)
  sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
    Edit.SoundFor s b e k (modelDigest s c m g 0) (.reset .release (consent s m)) ∧
    Edit.SoundFor s b e (managerKey s) (modelDigest s c m g 1) (.reset .accept (consent s m))

theorem grant (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b)
    (ctx : Checks s b c m e reads) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g ∧
      Agile.step e (domain s) m (action s m) (heir s) = some (next s m) ∧
      Agile.manager e (next s m) (heir s) = true := by
  obtain ⟨k,g,found,sign⟩ :=
    signer fork ctx.hash ctx.head (ctx.pre _ _ ctx.target) ctx.history auth
  obtain ⟨cover,env⟩ := ctx.source k g found
  obtain ⟨rel,acc⟩ := ctx.sound k g found sign.reusable
  have height : Edit.keyHeight k.key = 0 := by
    have reuse := sign.reusable
    cases key : k.key <;> simp [key,scheme,Agile.kind,Edit.keyHeight] at reuse ⊢
  have eq : Edit.issuerKey s b = Edit.signing k := by
    rw [Edit.signing,← sign.profile,← sign.material,height,← sign.height]
  have released := auth.release
  have accepted := auth.acceptance
  rw [Released,← sign.digest 0] at released
  rw [Consented,← sign.digest 1] at accepted
  exact ⟨k,g,found,sign,step found sign.release sign.advance sign.distinct
    (checked ctx.hash (ctx.pre _ _ cover) env rel eq released)
    (checked ctx.hash (ctx.pre _ _ ctx.target) ctx.env acc rfl accepted)⟩

end Blanc.Lift.FlatSafeOwner.Reset
