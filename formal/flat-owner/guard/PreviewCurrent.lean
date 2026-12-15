import FlatV.HookComplete
import FlatV.PreviewGate

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {cfg : Input} {b d : Devm}

theorem internal : Internal 0 := by
  intro s b d cfg M f n G tag S fork small base fits room ok run
  rw [workspace,Nat.add_assoc] at room
  obtain ⟨nz,enabled,_,_,_,same,left,p⟩ := transaction fork room ok run
  simp only [inputs,List.cons_append,List.nil_append] at p
  ow at p
  obr p with cap
  swap
  · exact (cap rfl).elim
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  have empty := returned ok p
  onorm at empty
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have hi := left.high
  exact ⟨Guard.current_iff.mpr ⟨nz,enabled,List.eq_nil_of_length_eq_zero (by rw [sliceD_length]; omega)⟩,
    same,f+128,left.wf,left.free,left.low,by omega⟩

/-- With a zero cap the code still checks the current transaction fact.
Only an empty evidence slice can yield true. -/
theorem preview_current (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    Guard.preview (permissions s b) 0 (atWord s 4) (atWord s 36)
      (s.data.sliceD 132 (cdw s 100) 0) = some true :=
  preview_abi internal fork image fresh sel offset run yes

theorem hook_current : Hook.Sound 0 := Hook.compiled rfl internal

end Blanc.Lift.FlatTransactionGuard
