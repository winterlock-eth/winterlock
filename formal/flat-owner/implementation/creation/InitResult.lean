import FlatV.InitMember
import FlatV.InitSettlement

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Frame settlement)
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- No hypothesis about the returned code, writes, initial storage or
gas remaining in the constructor. A successful zero-value creation with
the specified image and separated slots establishes the runtime invariant. -/
theorem deployed {msg : Msg} {post : Devm} {p : Profile} {pk : Nat}
    {reads : Agile.Row → Scheme → Prop}
    (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (dis : Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v)
    (success : processCreateMessage msg = .ok post) (clean : post.error = none) :
    Installed msg post p pk reads := by
  obtain ⟨_,run,err,gas⟩ := settlement msg post create fork zero success clean
  obtain ⟨_,exec,result,_⟩ := Member.install image bounds create fork zero dis frames run err gas
  rw [success] at exec
  cases exec
  exact result

end Blanc.Lift.Init.Member
