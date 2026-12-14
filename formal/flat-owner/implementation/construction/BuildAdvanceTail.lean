import FlatV.BuildAdvanceErase
import FlatV.InitAdvance

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b : Devm} {M : Mem} {G slot : Nat} {tag : B256} {S : List B256}

private theorem expStep {f : SFunc} {o : Outcome} {x y : B256}
    (charge : gExp + gExpbyte*y.bytecount = 60) (len : S.length < 1024)
    (tail : SFunc.RunExact cert.prog s (St b (B256.bexp x y :: S) M G) f o) :
    SFunc.RunExact cert.prog s (St b (x :: y :: S) M (G+60)) (.next (.reg .exp) f) o := by
  refine .next ?_ tail
  have h := Ninst.runCompiled_reg (sevm := s) (r := .exp) (by rintro ⟨⟩)
    (Rinst.runCore_exp_eq_ok (x := x) (y := y) (devm := St b (x :: y :: S) M (G+60)) rfl
      (by rw [charge,St.gasLeft]; omega) len)
  rw [charge,St.gasLeft,Nat.add_sub_cancel] at h
  exact h

private theorem firstCount (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 500) :
    SFunc.RunExact cert.prog s (St b (Nat.toB256 0 :: tag :: S) M (G+86))
      t_0ba1_c21 (.returned (St b (Nat.toB256 1 :: S) M G)) := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  owalk 14
  refine rx_not rfl (by wroom) ?_
  owalk 3
  refine rx_bs (by decide) ?_
  owalk 7
  exact rx_ret

def AdvanceOut (G : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ c m g, 65000+g ≥ G ∧ m.size = 2208 ∧ Pinned c ∧
    o = .returned (St c (Nat.toB256 2112 :: S) m g)

private theorem advance_finish {start : Nat} {u t : B256} (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = 2112)
    (fp : mword M 64 = Nat.toB256 2112)
    (pin : Pinned b) (len : S.length ≤ 24) (gas : 34500 ≤ G) (spent : start ≤ G+34000) :
    Reaches cert.prog s (St b (Nat.toB256 1 :: Nat.toB256 8 :: u :: Nat.toB256 0 :: t :: Nat.toB256 1632 ::
      Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G)
      t_08d0_c18 (AdvanceOut start S) := by
  have shift := fork.rules_shifts
  fpay 10
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 150
  fwalk 4
  fby expStep rfl (by wroom)
  fwalk 19
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) (v := Nat.toB256 2112) (n := 2112) rfl
    size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 2112 fee 3
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 1
  fwrite 2112 memsz 2112 fee 6
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 6
  fwrite 2144 memsz 2144 fee 7
  fwalk 9
  fwrite 2176 memsz 2176 fee 6
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,?_,?_,?_,rfl⟩
  · omega
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold Pinned
    simp only [hash_load,hash_store]
    exact pin

theorem advance_tail {start : Nat} (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = 2112) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 1728) (blank : words s b (slot+1) = 0)
    (pin : Pinned b) (len : S.length ≤ 24) (gas : 60000 ≤ G) (spent : start ≤ G+8500) :
    Reaches cert.prog s (St b (Nat.toB256 2112 :: Nat.toB256 slot :: Nat.toB256 1632 ::
      Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G)
      t_088f_c18 (AdvanceOut start S) := by
  have shift := fork.rules_shifts
  fpay 200
  fwalk 3
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 7
  fwrite 1728 memsz 2112 fee 3
  fwalk 2
  fwrite 64 memsz 2112 fee 3
  fwalk 1
  fby rx_mloadN (i' := 1728) (v := Nat.toB256 352) (n := 2112) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; rfl) (by wroom)
  fwalk 4
  fby rx_keccakN (i' := 1760) (sz' := 352) (n := 2112) (c := 96) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 1
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 20
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 160
  fwalk 14
  have ne : (slot+1)%2^256 ≠ slot%2^256 := by omega
  unfold FlatSafeOwner.words at blank
  onorm
  simp only [sto_afterSstore,ite_eq_right ne,blank]
  onorm
  fby rx_callRet rfl (firstCount fork (by wroom))
  refine advance_finish fork write ?_ ?_ ?_ len ?_ ?_
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp
  · unfold Pinned
    simp only [hash_load,hash_store]
    exact pin

  all_goals omega
end Blanc.Lift.Init.Member
