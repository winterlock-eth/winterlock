import FlatV.LiveDispatch

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {s : Sevm} {b : Devm} {G : Nat}

private theorem word {v : B256} (S : List B256) (room : S.length ≤ 10)
    (gas : 58 ≤ G) :
    Halts prog s (St b (v :: S) startMem G) t_01e2_c86 := by
  have sz : startMem.size = 96 := by unfold startMem; rw [Mem.size_write_word_at]; rfl
  have fp : Bytes.toB256 (startMem.read 64 32).1 = Nat.toB256 128 := by
    unfold startMem
    rw [read_write_word Mem.wf_empty,toB256_toU8_be]
  hpay 58
  unfold t_01e2_c86
  hwalk 2
  hby rx_mloadN (M := startMem) (i' := 64) (v := Nat.toB256 128) rfl sz (by decide) (by decide) fp (by wroom)
  hwalk 2
  hby rx_mstoreN (M := startMem) (v := v) (i' := 128) (c := 9) rfl sz (by decide) rfl
  hwalk 3
  hby rx_jump (fs := prog) (j := 136) (g := t_01d0_c136) rfl
  unfold t_01d0_c136
  hwalk 2
  have size : (startMem.write 128 v.toBytes).size = 160 := by rw [Mem.size_write_word_at,sz]; decide
  have free : Bytes.toB256 ((startMem.write 128 v.toBytes).read 64 32).1 = Nat.toB256 128 := by
    rw [read_write_disj (by unfold startMem; mem_disch) (Or.inl (by decide))]
    exact fp
  hby rx_mloadN (M := startMem.write 128 v.toBytes) (i' := 64) (v := Nat.toB256 128) rfl size (by decide) (by decide) free (by wroom)
  hwalk 4
  exact Halts.returnIn (i' := 128) (sz' := 32) rfl rfl size (by decide) (by decide)

/-- Success for the public planHash getter, including a cold storage read. -/
theorem plan_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (selector : cdw s 0 / 2^224 = 0x14afb633) (gas : 2385 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine succeeds (k := 182) (c := 135) (f := t_01d9_c182)
    image fresh fork value lo hi selector (by decide +kernel) rfl (by omega) ?_
  hpay 2176
  unfold t_01d9_c182
  hwalk 3
  refine Halts.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  hpay 69
  hwalk 1
  hby rx_jump (fs := prog) (j := 86) (g := t_01e2_c86) rfl
  exact word _ (by decide) (by omega)

end Blanc.Lift.FlatSafeOwner.Live
