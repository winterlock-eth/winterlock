import FlatV.CatalogBeginArg
import FlatV.ConfigWrite
import FlatV.LiveCommitManager

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f k G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private def Saved (b : Devm) (S : List B256) (M : Mem) (G : Nat) (o : Outcome) : Prop :=
  ∃ (u : Devm) (g : Nat), G ≤ g+170000 ∧ (∀ a, u.getCode a = b.getCode a) ∧
    o = .returned (St u S M g)

private theorem store (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (adapter : cdw s 36 < 2^160) (dep : cdw s 100 < 2^160) (bit : cdw s 196 ≤ 1)
    (stack : S.length ≤ 24) (gas : 170000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 k :: Nat.toB256 36 :: tag :: S) M G)
      t_3002_c88 (Saved b S M G) := by
  fpay 150
  fwalk 6
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 36<2^256)]
  fby rx_callRet rfl (arg160 adapter (by wroom))
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 7
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 50
  fwalk 8
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 150
  fwalk 7
  rw [show Nat.toB256 36 + Bytes.toB256 [64] = Nat.toB256 100 from rfl,
    dataWord_eq s 100,Nat.mod_eq_of_lt (by decide : 100<2^256)]
  fby rx_callRet rfl (arg160 dep (by wroom))
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 7
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 50
  fwalk 8
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 50
  fwalk 7
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 150
  fwalk 10
  rw [show Nat.toB256 36 + Bytes.toB256 [160] = Nat.toB256 196 from rfl,
    dataWord_eq s 196,Nat.mod_eq_of_lt (by decide : 196<2^256)]
  fby rx_callRet rfl (boolArg bit (by wroom))
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 12
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  fpay 12
  fwalk 2
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,by omega,?_,rfl⟩
  intro a
  simp only [code_store,code_load]

/-- The six-store helper returns to the caller without touching memory
or code. Reuse its successful-execution refinement for the storage frame. -/
theorem storeProfile (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f 1152)
    (adapter : cdw s 36 < 2^160) (dep : cdw s 100 < 2^160) (bit : cdw s 196 ≤ 1)
    (stack : S.length ≤ 24) (gas : 170000 ≤ G) :
    ∃ (u : Devm) (g : Nat), G ≤ g+170000 ∧
      (∀ j, (∀ i, i < 6 → j % 2^256 ≠ (k+i) % 2^256) → words s u j = words s b j) ∧
      (∀ a, u.getCode a = b.getCode a) ∧
      SFunc.RunExact prog s (St b (Nat.toB256 k :: Nat.toB256 36 :: tag :: S) M G)
        t_3002_c88 (.returned (St u S M g)) := by
  obtain ⟨_,⟨u,g,paid,code,rfl⟩,run⟩ := store (k := k) (M := M) (tag := tag)
    (b := b) fork write adapter dep bit stack gas
  obtain ⟨_,_,same,_⟩ := Config.writeProfile (n := 1152) fork
    ⟨f,room.wf,room.free,room.low,room.high⟩ (_root_.Blanc.Lift.Init.Member.erase_exact run)
  refine ⟨u,g,paid,?_,code,run⟩
  intro j away
  change sto u s.currentTarget j = sto b s.currentTarget j
  have eq := congrFun same j
  simp only [sto_St,Config.wrProfile,ite_eq_right (away 5 (by decide)),ite_eq_right (away 4 (by decide)),
    ite_eq_right (away 3 (by decide)),ite_eq_right (away 2 (by decide)),ite_eq_right (away 1 (by decide))] at eq
  have z : j % 2^256 ≠ k % 2^256 := away 0 (by decide)
  rw [ite_eq_right z] at eq
  exact eq

end Blanc.Lift.FlatSafeOwner.Live.Catalog
