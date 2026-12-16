import FlatV.CatalogHash
import FlatV.LiveDigest
import FlatV.ConfigDigest

/-! `configureDigest(signer, id, enable, deadline)` forward (entry 85): the
body words at the free pointer, then the body hash and `_statement`
(`body_fwd`, entry 165). Its value comes from `Config.digest` on the run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem digest {dl zN f L : Nat} {en id : B256} (fork : CoveredFork s.benvStat.fork)
    (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 1152 ≤ L) (hf : f + 4576 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 12)
    (gas : 40000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: en :: id :: Nat.toB256 zN :: tag :: S) M G) t_1054_c85
      (Ret1 L 40000 M S G) := by
  have push := fork.rules_push0
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  have hMb := hM
  have hM := hM'
  unfold t_1054_c85
  fpay 63
  fwalk 9
  rdfp
  fwalk 9
  wrt (f + 32)
  have s1 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (f + 64)
  have s2 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 25
  fwalk 5
  wrt (f + 96)
  have s3 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body_fwd fork (by wv) (by decide) hz gh
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0d3e_c85
  fpay 35
  fwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
