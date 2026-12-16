import FlatV.LiveStatement
import FlatV.RetireEncode

/-! `CALLDATACOPY` out of the potential, and the forward walks of the proof
bytes' ABI encoder (entry 204) and the adapter argument encoder (153). The
memory they leave is taken from the backward theorems (`bytesEncoded`,
`encoded`) applied to the constructed runs. -/

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

/-- `CALLDATACOPY` below the cap. -/
theorem Reaches.cdcopyP {di si sz : B256} {d' n' L : Nat} (hd : di.toNat = d') (hn : sz.toNat = n')
    (al : M.size % 32 = 0) (hL : L % 32 = 0) (hM : M.size ≤ L) (hin : d' + n' ≤ L)
    (gas : 3 + 3 * ceilDiv n' 32 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ (M' : Mem) (g : Nat), M'.size % 32 = 0 → M.size ≤ M'.size → M'.size ≤ L →
      M'.size ≤ max M.size (d' + n' + 31) →
      g + calculateMemoryGasCost M'.size + (3 + 3 * ceilDiv n' 32) = G + calculateMemoryGasCost M.size →
      calculateMemoryGasCost M'.size ≤ calculateMemoryGasCost L →
      (Mem.Wf M → Mem.Wf M') →
      (Mem.Wf M → ∀ j, j + 32 ≤ d' ∨ d' + n' ≤ j → FlatSafeOwner.mword M' j = FlatSafeOwner.mword M j) →
      M' = M.write d' (s.data.sliceD si.toNat n' 0) →
      Reaches fs s (St b S M' g) f P) :
    Reaches fs s (St b (di :: si :: sz :: S) M G) (.next (.reg .calldatacopy) f) P := by
  have le := memExtSize_le al d' n'
  have cap := memExt_cap (sz := n') (i := d') al hL hM hin
  have top : memExtSize M.size d' n' ≤ max M.size (d' + n' + 31) := by
    unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega
  have cm := calc_mono cap
  have cm0 := calc_mono le
  have sz' : (M.write d' (s.data.sliceD si.toNat n' 0)).size = memExtSize M.size d' n' :=
    Mem.size_write_of_size rfl al (sliceD_length _ _ _ _)
  refine Reaches.pay (3 + 3 * ceilDiv n' 32 +
      (calculateMemoryGasCost (memExtSize M.size d' n') - calculateMemoryGasCost M.size))
    (by omega) fun g eq => ?_
  refine Reaches.back (fun _ r => rx_calldatacopy (c := 3 + 3 * ceilDiv n' 32 +
      (calculateMemoryGasCost (memExtSize M.size d' n') - calculateMemoryGasCost M.size)) ?_ (by rw [hd, hn]) r)
    (k _ g ?_ ?_ ?_ ?_ ?_ ?_ (fun wf => wf.write _ _) ?_ rfl)
  · rw [St.extCost_eq rfl, hd, hn]; rfl
  · rw [sz']; exact memExtSize_32 al _ _
  · rw [sz']; exact le
  · rw [sz']; exact cap
  · rw [sz']; exact top
  · rw [sz']; omega
  · rw [sz']; exact cm
  · intro wf j hj
    unfold FlatSafeOwner.mword
    rw [read_write_disj wf (by rw [sliceD_length]; omega)]

end Blanc.Lift.Forward

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The end of an ABI `bytes` of length `n` at `q`: the length word, then
the data rounded up to whole words. -/
def bytesTop (q n : Nat) : Nat := q + 32 + (n + 31) / 32 * 32

/-- The proof bytes' encoder: length word at `q`, the calldata slice after
it, a zero word after the slice. -/
theorem bytes_fwd {cp pv : B256} {q n f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hpv : pv = Nat.toB256 q) (hn : n ≤ 32768) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + n + 64 ≤ L) (hq96 : 96 ≤ q) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 1000)
    (gas : 3500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (cp :: Nat.toB256 n :: pv :: tag :: S) M G) t_4b15_c204
      (RetP L 3500 M S G (bytesTop q n) f) := by
  subst hpv
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4b15_c204
  fpay 17
  fwalk 3
  wr (q)
  fpay 25
  fwalk 5
  have hr : ceilDiv n 32 ≤ 1024 := by unfold ceilDiv; split <;> omega
  refine Reaches.cdcopyP (d' := q + 32) (n' := n) (L := L) (by first | omega | (onorm <;> omega))
    (by first | omega | (onorm <;> omega)) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mc gc al grow hM top pot hcm wfk kk _
  have fp := (kk wf 64 (by omega)).trans fp
  have wf := wfk wf
  clear wfk kk top
  fpay 29
  fwalk 7
  wr (q + n + 32)
  fpay 62
  fwalk 16
  have e31 : (n + 31) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 =
      (n + 31) / 32 * 32 := by
    rw [show (115792089237316195423570985008687907853269984665640564039457584007913129639904 : Nat) =
      (2^251 - 1) * 2^5 by norm_num, and_mask, Nat.mod_eq_of_lt (by omega)]
    simp only [Nat.reducePow]
  exact Reaches.ret ⟨_, _, _, _, rfl, by unfold bytesTop; wv, by unfold bytesTop; omega, fp,
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

/-- The adapter argument encoder: seven head words at `q`, then the proof
bytes at `q + 224`. -/
theorem args_fwd {sv cp ht idx dg key par dep : B256} {q n f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hsv : sv = Nat.toB256 q) (hn : n ≤ 32768) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + n + 288 ≤ L) (hq96 : 96 ≤ q) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 4200 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (sv :: Nat.toB256 n :: cp :: ht :: idx :: dg :: key :: par :: dep :: tag :: S) M G)
      t_4b5c_c153 (RetP L 4200 M S G (bytesTop (q + 224) n) f) := by
  subst hsv
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4b5c_c153
  fpay 23
  fwalk 5
  wr (q)
  fpay 22
  fwalk 4
  wr (q + 32)
  fpay 22
  fwalk 4
  wr (q + 64)
  fpay 22
  fwalk 4
  wr (q + 96)
  fpay 28
  fwalk 6
  wr (q + 128)
  fpay 28
  fwalk 6
  wr (q + 160)
  fpay 22
  fwalk 4
  wr (q + 192)
  fpay 41
  fwalk 8
  refine Reaches.callRet (j := 204) (g := t_4b15_c204) rfl
    (bytes_fwd (q := q + 224) fork (by wv) hn hLb wf fp al hL hM (by omega) (by omega) lo (by omega)
      (by slen) (by omega)) RetP.ret fun D r _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx, top2, fp2, af2, hg2⟩ := r
  cases e2
  subst hx
  have cm2 := calc_mono af2.cap
  try unfold t_4bb6_c153
  fpay 45
  fwalk 13
  exact Reaches.ret ⟨_, _, _, _, rfl, rfl, top2, fp2, af2.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
