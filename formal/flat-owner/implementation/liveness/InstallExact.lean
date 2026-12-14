import FlatV.InstallJumps
import FlatV.InstallSettlement
import Local.JumpsFast

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Frame)
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem jumps_ok : Cert.jumpsOk code cert = true := by
  have fast : cert.all (fun e => jumpsOkNodeT code 12 codeTries cert.entries e.2 e.1.frame) = true := by
    decide +kernel
  simp only [jumpsOkNodeT_eq] at fast
  exact fast

/-- All jump destinations are instruction boundaries even when the pinned
implementation and arbitrary constructor argument bytes follow the prefix. -/
theorem jumps_creation (dataBytes : Bytes) :
    Cert.jumpsOk (creation dataBytes) cert = true := by
  apply Cert.jumpsOk_suffix (tail := FlatSafeOwner.code.data.toList ++ dataBytes) _ jumps_ok
  simp only [creation,List.toList_toArray]

theorem exact_frame {s : Sevm} {b d : Devm} {dataBytes : Bytes}
    (image : s.code = creation dataBytes)
    (run : SProg.RunExact prog s b d) : OwnerEvm.Proxy.Runs 0 s b (.ok d) := by
  have suffix : (creation dataBytes).data.toList =
      code.data.toList ++ (FlatSafeOwner.code.data.toList ++ dataBytes) := by
    simp only [creation,List.toList_toArray]
  exact lift_exact_noExec (suffix_checked suffix) (jumps_creation dataBytes) image
    (progNoExec_of_all (by decide +kernel)) run

/-- Sufficient raw walk interface. Neither a Jaune execution nor a successful
settlement is a premise. The only gas estimate needed is for the walk. -/
theorem installs_exact {msg : Msg} {raw : Devm} {pk cost : Nat} {p : Profile}
    {reads : Agile.Row → Scheme → Prop}
    (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (dis : Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v)
    (gas : cost + 9000 ≤ msg.gas)
    (run : SProg.RunExact prog (frame msg) (entry msg) raw) (spent : msg.gas - raw.gasLeft ≤ cost) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post p pk reads ∧
      post.gasLeft = raw.gasLeft - 9000 ∧ msg.gas - (cost + 9000) ≤ post.gasLeft :=
  installs image bounds create fork zero dis frames gas (exact_frame image run) spent

end Blanc.Lift.Init.Member
