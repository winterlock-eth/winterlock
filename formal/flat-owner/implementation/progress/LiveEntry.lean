import FlatV.LiveDispatch
import FlatV.LiveDecode
import FlatV.RetireFront

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b : Devm}

theorem startRoom : Room startMem 128 1152 := by
  unfold startMem
  refine ⟨by mem_disch,?_,by decide,by decide⟩
  rw [read_write_word Mem.wf_empty,toB256_toU8_be]

theorem startSize : startMem.size = 96 := by
  unfold startMem
  rw [Mem.size_write_word_at]
  rfl

/-- Dispatch and ABI decoding pass the group, proof slice, actor and
survivor to retireGroup. Its return must cover the last JUMPDEST. -/
theorem retireEntry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = retireSelector) (off : cdw s 68 = 128)
    (fits : 164 + cdw s 132 ≤ s.data.length) (hi : s.data.length < 2^64)
    (actor : cdw s 4 < 2^128) (group : cdw s 36 < 2^64) (sur : cdw s 100 < 2^128)
    (gas : 1500 ≤ b.gasLeft)
    (main : ∀ G, b.gasLeft-1500 ≤ G → ∃ u N g,
      SFunc.RunExact prog s (St b [Nat.toB256 (cdw s 100), proofLen s, proofPtr s,
        Nat.toB256 (cdw s 36), Nat.toB256 (cdw s 4), Nat.toB256 422,
        Nat.toB256 retireSelector] startMem G) t_109a_c57
        (.returned (St u [Nat.toB256 retireSelector] N (g+1)))) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine succeeds (k := 160) (c := 110) (f := t_04ad_c160)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ?_
  obtain ⟨h,cost,args⟩ := decode (b := b) (M := startMem)
    (G := b.gasLeft-(110+74)-23) (tag := Nat.toB256 1211)
    (S := [Nat.toB256 422, Nat.toB256 retireSelector])
    fork (by decide) (by omega) off fits hi actor group sur
  obtain ⟨u,N,g,run⟩ := main (h-12) (by omega)
  refine ⟨St u [Nat.toB256 retireSelector] N g,?_⟩
  rw [show b.gasLeft-(110+74) = b.gasLeft-(110+74)-23+23 by omega]
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_callRet rfl args ?_
  rw [show h = h-12+12 by omega]
  owalk 2
  refine rx_callRet rfl run ?_
  exact rx_dest rx_stop

end Blanc.Lift.FlatSafeOwner.Live
