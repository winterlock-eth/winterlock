import FlatV.MigrationSequence
import FlatV.ConfigBridge
import Flat.Agile.Evidence

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}
open Flat Flat.Policy

/-- Apply the generic configuration bridge at the final call. In every
later represented history, all credentials on the retired scheme lose
their vote, including credentials whose rows have not been edited. -/
theorem permanent {codec : Codec} {m later : Agile.State} {e : Agile.Env}
    {reads : Agile.Row → Scheme → Prop}
    (args : Change s b z r) (off : cdw s 228 = 0) (success : Success s b d)
    (ctx : Config.Context s b d codec m e reads)
    (history : Agile.Run (domain s) (Config.next s m) later) :
    later.catalog (Config.target s) = .retired ∧
    ∀ (env : Agile.Env) (ask : Agile.Demand) (a : Agile.Approval) (k : Credential)
      (g : Local.Group), Agile.row later ⟨a.group,a.q.id⟩ = some (k,g) →
        scheme k.key = Config.target s → Agile.base env (domain s) later ask a = false := by
  have h := args.call
  obtain ⟨_,group,_,_,_,step,_,_⟩ :=
    Config.configure_bridge h.image h.fresh h.fork h.selector success.1.some ctx
  have retired : later.catalog (Config.target s) = .retired :=
    Agile.retired (order := Config.order s m group) step
      (by simp only [Config.order,Config.switch,ite_eq_left off]) history
  refine ⟨retired,?_⟩
  intro env ask a k g found same
  cases yes : Agile.base env (domain s) later ask a with
  | false => rfl
  | true =>
    have active := (Agile.uses_active yes found).2.2
    simp [Agile.active,same,retired] at active

end Blanc.Lift.FlatSafeOwner.Live.Migration
