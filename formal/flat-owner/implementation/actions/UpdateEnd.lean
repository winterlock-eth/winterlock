import FlatV.UpdateEntryDigest
import FlatV.LiveManager
import FlatV.EditSurvivor

/-! Join 23 of `edit` (blocks 13d5 and 13de): `_manager(survivor)` (119) on
the state after the writes, then the return of the body (entry 87). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option maxRecDepth 8192 in
/-- The survivor names a manager in the final state: the body returns. -/
theorem finish {f L : Nat} {E x : B256} (fork : CoveredFork s.benvStat.fork) (shape : EditShape s)
    (gh : GenesisHashes s b) (mgr : Edit.Survivor s b)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 768 ≤ L) (hf : f + 4224 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 71000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (E :: x :: (args s ++ tag :: S)) M G) t_13d5_c23 (Ret0 L 71000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  simp only [args, List.cons_append, List.nil_append]
  unfold t_13d5_c23
  fpay 20
  fwalk 4
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd fork shape.survivor gh mgr hLb wf fp al hL hM hf lo sz (by slen) (by omega)) Ret0.ret
    fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  have cm := calc_mono af1.cap
  try unfold t_13de_c23
  fpay 37
  fwalk 10
  exact Reaches.ret ⟨_, _, _, rfl, af1, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
