import FlatV.LiveLeaf
import FlatV.RowLoad

/-! Forward walk of `_load(row)` (entry 177): the Row and Key structs are
allocated and filled from the five stored words, with the profile ID taken
from storage or from `Profiles.builtinId`. -/
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- From entry 33 on: the key fields and the row's stamp, era and epoch. -/
private theorem loadTail {x code K z : B256} {P P' F f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hp : P = f + 320) (hp' : P' = f + 320) (hF : F = f) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 (f + 512)) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 512 ≤ L) (lo : 128 ≤ f) (room : S.length ≤ 1000)
    (gas : 9000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (x :: Nat.toB256 P :: Nat.toB256 P' :: code :: K :: Nat.toB256 F :: z :: tag :: S) M G) t_1ef6_c33
      (Ret1 L 9000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_1ef6_c33
  fpay 14
  fwalk 2
  wr (f + 320)
  fpay 13
  fwalk 1
  sl
  fpay 31
  fwalk 7
  wr (f + 352)
  fpay 19
  fwalk 3
  sl
  fpay 40
  fwalk 10
  wr (f + 384)
  fpay 51
  fwalk 13
  wr (f + 416)
  fpay 39
  fwalk 9
  wr (f + 448)
  fpay 54
  fwalk 14
  wr (f + 480)
  fpay 16
  fwalk 2
  wr (f)
  fpay 19
  fwalk 3
  sl
  fpay 28
  fwalk 6
  wr (f + 32)
  fpay 22
  fwalk 4
  sl
  fpay 37
  fwalk 9
  wr (f + 64)
  fpay 45
  fwalk 11
  wr (f + 96)
  fpay 28
  fwalk 4
  ret1

/-- `_load(row)` (entry 177) returns, spending at most 14,000 gas. -/
theorem load_fwd {z : B256} {f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 512 ≤ L) (lo : 128 ≤ f) (room : S.length ≤ 980) (sz : 96 ≤ M.size)
    (gas : 14000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (z :: tag :: S) M G) t_1e38_c177 (Ret1 L 14000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_1e38_c177
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wrfp (f + 320)
  fpay 27
  fwalk 6
  wr (f + 128)
  fpay 25
  fwalk 5
  wr (f + 160)
  fpay 28
  fwalk 6
  wr (f + 192)
  fpay 25
  fwalk 5
  wr (f + 224)
  fpay 25
  fwalk 5
  wr (f + 256)
  fpay 25
  fwalk 5
  wr (f + 288)
  fpay 16
  fwalk 2
  wr (f)
  fpay 28
  fwalk 6
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 25
  fwalk 5
  wr (f + 96)
  fpay 22
  fwalk 4
  wr (0)
  fpay 16
  fwalk 2
  wr (32)
  fpay 70
  fwalk 3
  kc (0) 64 42
  fwalk 3
  sl
  fpay 31
  fwalk 1
  rdfp
  fwalk 5
  wrfp (f + 512)
  fpay 58
  fwalk 12
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · unfold t_1ee3_c177
    fpay 40
    fwalk 3
    refine Reaches.callRet (j := 205) (g := t_37f6_c205) rfl
      (builtinId_fwd fork (by simp only [List.length_set, List.length_cons]; omega) (by omega))
      Leaf1.ret fun D q _ => ?_
    obtain ⟨b1, x1, g1, e1, hg1⟩ := q
    cases e1
    unfold t_1eeb_c177
    fpay 20
    fwalk 2
    refine Reaches.jump (g := t_1ef6_c33) rfl ?_
    simp only [List.set]
    onorm
    refine Reaches.mono (loadTail fork ?_ ?_ ?_ hLb wf fp al hL hM hf lo (by omega) ?_)
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
    all_goals omega
  · unfold t_1ef0_c177
    fpay 20
    fwalk 4
    sl
    simp only [List.set]
    onorm
    refine Reaches.mono (loadTail fork ?_ ?_ ?_ hLb wf fp al hL hM hf lo (by omega) ?_)
      fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
    all_goals omega

end Blanc.Lift.FlatSafeOwner.Live
