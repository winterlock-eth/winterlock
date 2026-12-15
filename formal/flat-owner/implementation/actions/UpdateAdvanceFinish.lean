import FlatV.UpdateAdvanceMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b before : Devm} {M : Mem} {f pad G start : Nat}
    {v a old slot ptr dest tag : B256} {S : List B256}

private theorem expStep {f : SFunc} {o : Outcome} {x y : B256}
    (charge : gExp + gExpbyte*y.bytecount = 60) (len : S.length < 1024)
    (tail : SFunc.RunExact prog s (St b (B256.bexp x y :: S) M G) f o) :
    SFunc.RunExact prog s (St b (x :: y :: S) M (G+60)) (.next (.reg .exp) f) o := by
  refine .next ?_ tail
  have h := Ninst.runCompiled_reg (sevm := s) (r := .exp) (by rintro ⟨⟩)
    (Rinst.runCore_exp_eq_ok (x := x) (y := y) (devm := St b (x :: y :: S) M (G+60)) rfl
      (by rw [charge,St.gasLeft]; omega) len)
  rw [charge,St.gasLeft,Nat.add_sub_cancel] at h
  exact h

theorem advanceFinish (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = f+480+pad)
    (fp : mword M 64 = Nat.toB256 (f+480))
    (hi : f≤78000) (af : (f+pad)%32=0) (small : pad<32)
    (code : ∀ i, b.getCode i=before.getCode i)
    (stack : S.length ≤ 36) (gas : 41000 ≤ G) (spent : start ≤ G+79000) :
    Reaches prog s (St b (v :: Nat.toB256 8 :: a :: old :: slot :: Nat.toB256 f ::
      ptr :: dest :: tag :: S) M G) t_1ce4_c97 (AdvancedTo before start f pad S) := by
  fpay 10
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 150
  fwalk 4
  fby expStep rfl (by wroom)
  fwalk 15
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) (v := Nat.toB256 (f+480)) rfl size
    (by omega) (by omega) fp (by wroom)
  fwalk 4
  rowMove size -> a0 atIndex 64 withSize (f+480+pad) padding 0
  fpay 10
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 10
  fwalk 1
  rowMove a0 -> a1 atIndex (f+480) withSize (f+512+pad) padding pad
  fpay 30
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  rowMove a1 -> a2 atIndex (f+512) withSize (f+544+pad) padding pad
  fpay 50
  fwalk 9
  rowMove a2 -> a3 atIndex (f+544) withSize (f+576+pad) padding pad
  fpay 40
  fby rx_pop
  fby row_swap4
  fby row_swap3
  fby rx_pop
  fby rx_pop
  fby rx_pop
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,_,?_,a3,?_,rfl⟩
  · omega
  · intro i
    simp only [code_load,code_store,code]

end Blanc.Lift.FlatSafeOwner.Live.Update
