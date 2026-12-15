import FlatV.ViewFlags
import FlatV.RowMemory
import FlatV.LivePlan
import FlatV.Select

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm}

private theorem stored (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = 0x143e55e0 ∨ cdw s 0 / 2^224 = 0x14afb633)
    (run : Exec 0 s b (.ok d)) :
    d.output = toU8 (be 32 (if cdw s 0 / 2^224 = 0x143e55e0 then
      sto b s.currentTarget 0 % 2^64 else sto b s.currentTarget 1)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨fn,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
    · onorm at bad
      omega
  ow at p
  obrto p with first
  swap
  · onorm at first
    omega
  ow at p
  obrto p with second
  · onorm at second
    rw [ite_eq_right (by omega)]
    ow at p
    obrto p with third
    · onorm at third
      omega
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨_,eq,out,_⟩ := ric_return p
    cases eq
    onorm at out
    mem_simp at out
    onorm at out
    mem_simp at out
    onorm at out
    mem_simp at out
    exact out
  onorm at second
  rw [ite_eq_left (by omega)]
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  mem_simp at out
  onorm at out
  mem_simp at out
  onorm at out
  mem_simp at out
  rw [mask64] at out
  simpa (disch := omega) only [Nat.mod_eq_of_lt] using out

def planSelector : Nat := 0x14afb633
def eraSelector : Nat := 0x143e55e0

theorem planHash (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = planSelector) (gas : 2385 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 (sto b s.currentTarget 1)) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  unfold planSelector at sel
  obtain ⟨post,⟨run⟩,unique⟩ := plan_succeeds image fresh fork value lo hi sel gas
  have eq := stored image fresh fork (.inr sel) run
  rw [ite_eq_right (by omega)] at eq
  exact ⟨post,⟨run⟩,eq,Routes.view_storage image fresh fork run (by rw [sel]; decide),unique⟩

private theorem eraWord {v : B256} {S : List B256} {G : Nat}
    (room : S.length ≤ 4) (gas : 80 ≤ G) :
    Halts prog s (St b (v :: S) startMem G) t_01c6_c86 := by
  have sz : startMem.size = 96 := by unfold startMem; rw [Mem.size_write_word_at]; rfl
  have fp : Bytes.toB256 (startMem.read 64 32).1 = Nat.toB256 128 := by
    unfold startMem
    rw [read_write_word Mem.wf_empty,toB256_toU8_be]
  hpay 80
  hwalk 2
  hby rx_mloadN (M := startMem) (i' := 64) (v := Nat.toB256 128) rfl sz (by decide) (by decide) fp (by wroom)
  hwalk 5
  hby rx_mstoreN (M := startMem) (i' := 128) (c := 9) rfl sz (by decide) rfl
  hwalk 2
  exact finishWord (by omega) room

theorem era (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = eraSelector) (gas : 2400 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 (sto b s.currentTarget 0 % 2^64)) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  unfold eraSelector at sel
  suffices tail : Halts prog s (St b [Nat.toB256 0x143e55e0] startMem (b.gasLeft - (113+74))) t_01b3_c182 by
    obtain ⟨post,⟨run⟩,unique⟩ := succeeds (k := 182) (c := 113) (f := t_01b3_c182)
      image fresh fork value lo hi sel (by decide +kernel) rfl (by omega) tail
    have eq := stored image fresh fork (.inl sel) run
    rw [ite_eq_left sel] at eq
    exact ⟨post,⟨run⟩,eq,Routes.view_storage image fresh fork run (by rw [sel]; decide),unique⟩
  have push := fork.rules_push0
  hpay 2213
  hwalk 2
  refine Halts.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  hpay 110
  hwalk 5
  hby rx_jump (fs := prog) (j := 86) (g := t_01c6_c86) rfl
  exact eraWord (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
