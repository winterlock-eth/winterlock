import FlatV.ConfigFrame
import FlatV.ConfigGrant

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d u : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {k : Credential} {g : Local.Group}

/-- The model half of `step`: given that the issuer is a manager of the pre-state
and the survivor one of the resulting state, the order is permitted (stamp, era,
phase change, presence for enabling, the signature with the call's deadline) and the
deadline model's configure step at the block's time succeeds. `step` derives both
manager facts from storage. -/
theorem model_step (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (effect : Effect s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (data : s.data.length < 2^256)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (cover : RepAt c (words s b) m (actor s) (target s))
    (row : Agile.row m (actor s) = some (k,g)) (mgr : Agile.manager e.votes m (actor s) = true)
    (observed : cdw s 228 ≠ 0 → PresentFor u (targetId s) (proposed s))
    (env : TargetEnvironment s u e.votes)
    (sound : Agile.kind (scheme k.key) = false → VerifierSound s b c m e k g)
    (sur : Agile.manager e.votes (next s m g) (survivor s) = true) :
    Agile.kind (scheme k.key) = false ∧
      modelDigest s c m g = configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m g) (survivor s) = some (next s m g) := by
  have kind : Agile.kind (scheme k.key) = false := by
    simp [Agile.manager,row] at mgr
    exact mgr.1.2
  obtain ⟨digest,signed⟩ := grant fork auth hash genesis data src row kind (sound kind)
  obtain ⟨can,present⟩ := permittedSwitch hash auth effect observed cover env
  have permitted : Agile.permitted (e.signing (action s m g)) (domain s) m (order s m g)
      ((configProof s).map UInt8.toNat) = true := by
    have verify : (e.signing (action s m g)).verify k.key (.configure (domain s) (order s m g))
        ((configProof s).map UInt8.toNat) = true := by
      simp only [Deadline.Env.signing, Deadline.managed, action, Deadline.deadlineOf, ↓reduceIte]
      exact signed
    have mgr' : Agile.manager (e.signing (action s m g)) m (actor s) = true := by
      rw [manager_signing]; exact mgr
    have present' : (switch s == Agile.Switch.retire ||
        Agile.present (e.signing (action s m g)) (target s)) = true := present
    simp only [Agile.permitted,order,row,Option.any_some,mgr',can,Bool.and_eq_true,decide_eq_true_eq]
    simp only [order] at present' verify
    simp only [present', verify, and_self]
  have candidate : Agile.candidate (e.signing (action s m g)) (domain s) m
      (Deadline.plain (action s m g)) = some (next s m g) := by
    rw [show Deadline.plain (action s m g) = .configure (order s m g) ((configProof s).map UInt8.toNat) from rfl,
      Agile.candidate,ite_eq_left permitted]
    rfl
  have ok : Agile.step (e.signing (action s m g)) (domain s) m (Deadline.plain (action s m g))
      (survivor s) = some (next s m g) := by
    have sur' : Agile.manager (e.signing (action s m g)) (next s m g) (survivor s) = true := by
      rw [manager_signing]; exact sur
    rw [Agile.step,candidate]
    simp [Option.filter,sur']
  exact ⟨kind,digest,deadline_step ok (by simp [action, Deadline.Action.deadlines, auth.current])⟩

end Blanc.Lift.FlatSafeOwner.Config
