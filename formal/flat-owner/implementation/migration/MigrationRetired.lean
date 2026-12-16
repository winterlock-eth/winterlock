import FlatV.MigrationSequence
import FlatV.ConfigBridge
import Flat.Agile.Evidence

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}
open Flat Flat.Policy

/-- Apply the generic configuration bridge at the final call: for the call's
manager inspections and every interpretation of the pre-state (`Config.Context`),
the model's configure step retires the scheme, and in every later run of the
deadline model all credentials on the retired scheme lose their vote, including
credentials whose rows have not been edited. -/
theorem permanent (args : Change s b z r) (off : cdw s 228 = 0) (success : Success s b d) :
    ∃ (i : Inspection s b (actor s)) (j : Inspection s d (Config.survivor s)) (u : Devm),
    ∀ (codec : Codec) (m : Agile.State) (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop),
    Config.Context s b d i j u codec m e reads →
    ∃ g, ∀ later, Deadline.Run (domain s) (Config.next s m g) later →
      later.catalog (Config.target s) = .retired ∧
      ∀ (env : Agile.Env) (ask : Agile.Demand) (a : Agile.Approval) (k : Credential)
        (grp : Local.Group), Agile.row later ⟨a.group, a.q.id⟩ = some (k, grp) →
          scheme k.key = Config.target s → Agile.base env (domain s) later ask a = false := by
  have h := args.call
  obtain ⟨_, _, i, j, u, _, _, bridge⟩ :=
    Config.configure_bridge h.image h.fresh h.fork h.selector success.1.some
      (lt_trans h.limit (by decide : 2^64 < (2:Nat)^256))
  refine ⟨i, j, u, fun codec m e reads ctx => ?_⟩
  obtain ⟨_, g, _, _, _, step, _, _⟩ := bridge codec m e reads ctx
  refine ⟨g, fun later history => ?_⟩
  have retired : later.catalog (Config.target s) = .retired :=
    Agile.retired (order := Config.order s m g) (Deadline.lands step).2
      (by simp only [Config.order, Config.switch, ite_eq_left off]) (Deadline.forget history)
  refine ⟨retired, ?_⟩
  intro env ask a k grp found same
  cases yes : Agile.base env (domain s) later ask a with
  | false => rfl
  | true =>
    have active := (Agile.uses_active yes found).2.2
    simp [Agile.active, same, retired] at active

end Blanc.Lift.FlatSafeOwner.Live.Migration
