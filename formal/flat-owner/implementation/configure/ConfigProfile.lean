import FlatV.PresenceEnvironment
import FlatV.EditCalls
import FlatV.EnrollmentDecode

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G u : Nat} {tag : B256} {S : List B256}

def proposed (s : Sevm) : Profile :=
  ⟨cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164, decide (cdw s 196 ≠ 0)⟩

structure ProfileAt (M : Mem) (f : Nat) (p : Profile) : Prop where
  lo : 128 ≤ f
  adapter : mword M f = Nat.toB256 p.adapter
  runtime : mword M (f+32) = Nat.toB256 p.runtime
  dependency : mword M (f+64) = Nat.toB256 p.dependency
  dependencyRuntime : mword M (f+96) = Nat.toB256 p.dependencyRuntime
  parameters : mword M (f+128) = Nat.toB256 p.parameters
  oneTime : mword M (f+160) = Nat.toB256 (if p.oneTime then 1 else 0)
  adapterBound : p.adapter < 2^160
  dependencyBound : p.dependency < 2^160

theorem boolArg {x : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: tag :: S) M G) t_2a11_c121 (.returned d))
    (bound : x < 2^256) : ∃ g, d = St b S M g ∧ x ≤ 1 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  simp only [Nat.reducePow] at bound
  onorm at h eq
  cases eq
  exact ⟨g,rfl,by split_ifs at h <;> omega⟩

end Blanc.Lift.FlatSafeOwner.Config
