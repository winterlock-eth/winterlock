import FlatV.RecoverCopy
import FlatV.LiveManager
import FlatV.ResetFinal
import FlatV.LiveBuiltin

/-! The tail of `reset`'s body, forward (entry 124 from t_08c4_c124): `next.row` decoded again
(entry 94), `_manager(next.row)` (entry 119) on the state after `_install`, and the return. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem finish {E x f L : Nat} (fork : CoveredFork s.benvStat.fork) (hr : cdw s 68 < 2^128)
    (gh : GenesisHashes s b) (mgr : Manager s b (Nat.toB256 (cdw s 68)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 768 ≤ L) (hf : f + 4224 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (Reset.acceptPos s) ::
      Nat.toB256 (Reset.releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_08c4_c124 (Ret0 L 72000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_08c4_c124
  fpay 46
  swalk 10
  refine Reaches.callRet (j := 94) (g := t_409e_c94) rfl (rowArg fork hr (by slen) (by omega)) Leaf1.ret
    fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := Reset.rowArg run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := St.state_inj eq1
  subst hx1
  clear eq1
  try unfold t_08d7_c124
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd fork hr (gh.state sb1) ((Manager.state sb1 _).mpr mgr) hLb wf fp al hL hM hf lo sz
      (by slen) (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_08dc_c124
  fpay 31
  swalk 7
  exact Reaches.ret ⟨_, _, _, rfl, af2, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Recover
