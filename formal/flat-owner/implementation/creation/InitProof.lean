import FlatV.InitDeposit
import FlatV.InitPath
import FlatV.InitEnd

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Writes stamp Distinct empty_storage)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {s : Sevm} {b d : Devm} {pk : Nat} {p : Profile}

/-- From PC zero of the full creation image to all storage words and
the proxy bytes returned by the constructor. -/
theorem constructor_run (image : s.code = creation (args p pk)) (bounds : Bounds p pk)
    (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (empty : ∀ j, words s b j = 0) (dis : Distinct s p pk) (run : Exec 0 s b (.ok d)) :
    p.oneTime = false ∧ pk ≠ 0 ∧ ProfileMatches b p ∧ p.adapter < 2^160 ∧
      p.dependency < 2^160 ∧ Writes s d p pk ∧ stamp s p pk ≠ 0 ∧
      d.output = FlatProxy.runtime.toList := by
  obtain ⟨reuse,nz,matched,ad,dep,init⟩ := path image bounds fresh fork empty run
  exact ⟨reuse,nz,matched,ad,dep,finishBook fork dis bounds.material init⟩

abbrev frame (msg : Msg) := initSevm (processCreateMessage.msg msg)
abbrev entry (msg : Msg) := initDevm (processCreateMessage.msg msg)

theorem constructor_frame {msg : Msg} (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (fork : CoveredFork msg.benv.stat.fork) (dis : Distinct (frame msg) p pk)
    (run : Runs 0 (frame msg) (entry msg) (.ok d)) :
    p.oneTime = false ∧ pk ≠ 0 ∧ ProfileMatches (entry msg) p ∧ p.adapter < 2^160 ∧
      p.dependency < 2^160 ∧ Writes (frame msg) d p pk ∧ stamp (frame msg) p pk ≠ 0 ∧
      d.output = FlatProxy.runtime.toList := by
  refine constructor_run (s := frame msg) (b := entry msg) image bounds ⟨rfl,rfl⟩ fork ?_ dis run.some
  intro j
  have empty : (entry msg).getStor (frame msg).currentTarget = .empty := empty_storage msg
  change (((entry msg).getStor (frame msg).currentTarget).get (Nat.toB256 j)).toNat = 0
  rw [empty,Stor.get_eq_getD_find?,Stor.find?_empty]
  rfl

end Blanc.Lift.Init.Member
