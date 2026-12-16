import FlatV.CatalogArgs
import FlatV.ConfigHash
import FlatV.LiveStatement

/-! `p.id()` forward: the ABI encoder of the type tag and the six profile
words (entry 206) and the hash of the encoding (entry 183). Which word the
hash is comes from the configure folder's `Config.hash` on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The profile encoder (entry 206): the type tag and the six words of the
memory profile at `p`, written at `q`; returns `q + 224`. -/
theorem encode {tw qv : B256} {p q f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hqv : qv = Nat.toB256 q) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + 224 ≤ L) (hq96 : 96 ≤ q) (hp : p + 192 ≤ M.size)
    (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (qv :: Nat.toB256 p :: tw :: tag :: S) M G) t_4878_c206
      (RetP L 600 M S G (q + 224) f) := by
  subst hqv
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4878_c206
  fpay 17
  fwalk 3
  wr (q)
  fpay 49
  fwalk 10
  rd (p)
  fwalk 2
  wr (q + 32)
  fpay 31
  fwalk 3
  rd (p + 32)
  fwalk 3
  wr (q + 64)
  fpay 37
  fwalk 4
  rd (p + 64)
  fwalk 4
  wr (q + 96)
  fpay 31
  fwalk 3
  rd (p + 96)
  fwalk 3
  wr (q + 128)
  fpay 31
  fwalk 3
  rd (p + 128)
  fwalk 3
  wr (q + 160)
  fpay 37
  fwalk 3
  rd (p + 160)
  fwalk 5
  wr (q + 192)
  fpay 43
  fwalk 2
  refine Reaches.jump (g := t_0460_c3) rfl ?_
  try unfold t_0460_c3
  fwalk 6
  exact Reaches.ret ⟨_, _, _, _, rfl, by onorm, by omega, fp,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- `p.id()` (entry 183) of the memory profile at `p`: the encoding after a
length word at the free pointer, the pointer moved past it, the hash. -/
theorem hash {p f L : Nat} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 320 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (hp : p + 192 ≤ M.size)
    (room : S.length ≤ 900)
    (gas : 1000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 p :: tag :: S) M G) t_16f9_c183 (Ret1 L 1000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_16f9_c183
  fpay 54
  fwalk 5
  rdfp
  fwalk 7
  refine Reaches.callRet (j := 206) (g := t_4878_c206) rfl
    (encode (q := f + 32) fork (by onorm; congr 1; omega) hLb wf fp al hL hM
      (by omega) (by omega) hp lo fin (by slen) (by omega)) RetP.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx, top2, fp, af2, hg2⟩ := q
  cases e2
  subst hx
  have wf := af2.wf
  have al := af2.al
  have grow2 := af2.grow
  have hM : m2.size ≤ L := af2.cap
  have hcm := calc_mono hM
  try unfold t_147f_c24
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wr (f)
  have v0 : mword Mw f = Nat.toB256 224 := vk.trans (by wv)
  fpay 16
  fwalk 2
  wrfp (f + 256)
  carry v0 f
  fpay 110
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 224 72
  fwalk 5
  exact Reaches.ret ⟨_, _, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
