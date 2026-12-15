import FlatV.HookComplete
import FlatV.ViewThreshold

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm Flat FlatSafeOwner Hook
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Identify the verified guard image, session and two getter observations.
Only the header owners need code binding and nonprecompile premises. -/
structure Invocation (s : Sevm) (b : Devm) (w : Bundle.Session) (cap : Nat)
    (pin : Bundle.Runtime) : Prop where
  fork : CoveredFork s.benvStat.fork
  image : s.code = FlatTransactionGuard.code
  fresh : Exec.FreshEntry s b
  method : cdw s 0 / 2^224 = Hook.selector
  success : ∃ d, Nonempty (Exec 0 s b (.ok d))
  replies : Replies s b w.tx.nonce w.threshold
  headers : 65*w.threshold ≤ length s
  safe : account = w.tx.account.safe
  runtime : w.pin = pin
  hash : ownerRuntime = kec w.pin.image.data.toList
  permissionsEq : permissions s b = w.allow
  limit : w.cap = cap
  pinned : Views.Pinned s b ownerRuntime (offset s) w.threshold pin.image

def Outcome (s : Sevm) (b : Devm) (w : Bundle.Session) (calls : Nat → Views.Call) :=
  ∃ xs obs, let v := {w with observe := obs}
    Views.Scanned w b (bundle s) s.caller.toB256.toNat xs ∧
    Safe.check (Bundle.rules v) w.tx (xs.map (Bundle.vote v)) = true ∧
    (xs.map Bundle.Part.owner).Nodup ∧ xs.length = w.threshold ∧
    ∀ x ∈ xs, Views.Observed w b x (calls x.owner) (obs x.owner) ∧ Bundle.Counted v x (obs x.owner)

theorem compose {s : Sevm} {b : Devm} {w : Bundle.Session} {cap : Nat} {pin : Bundle.Runtime}
    {calls : Nat → Views.Call} (sound : Hook.Sound cap) (bound : cap ≤ 256)
    (entry : Invocation s b w cap pin) (answers : Hook.Rows s b w.threshold cap (Views.rows b))
    (safe : Views.Validated w b (bundle s) calls) :
    Outcome s b w calls := by
  obtain ⟨d,⟨run⟩⟩ := entry.success
  obtain ⟨xs,parsed⟩ := sound entry.fork entry.image entry.fresh entry.method run
    entry.replies entry.headers answers
  rw [entry.safe,entry.hash,entry.permissionsEq,← entry.limit] at parsed
  have scan : Views.Scanned w b (bundle s) s.caller.toB256.toNat xs := parsed
  obtain ⟨obs,counted,distinct,size,all⟩ :=
    Views.countedCalls scan (entry.limit.le.trans bound) safe
  exact ⟨xs,obs,scan,counted,distinct,size,all⟩

end Blanc.Lift.FlatTransactionGuard
