import FlatV.ViewFlags
import FlatV.ViewWalks
import FlatV.LiveLeaf
import FlatV.LivePlanHash
import FlatV.DigestMemory

/-! `era()` and `planHash()`. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

def planSelector : Nat := 0x14afb633
def eraSelector : Nat := 0x143e55e0

/-- `planHash()` returns the stored plan hash once a reset has begun an era,
and in era 1 the genesis plan computed from the key in the member's code. -/
theorem planHash (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = planSelector) (gas : 7500 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 (planWord s b)) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine readView (k := 236) (cost := 113) (f := t_01c4_c236) image fresh fork value lo hi sel
    (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  obtain ⟨L, hL1024⟩ : ∃ L, L = 1024 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 98 := by subst hL1024; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  unfold t_01c4_c236
  fpay 20
  fwalk 3
  refine Reaches.callRet (j := 113) (g := t_0400_c113) rfl
    (planW_fwd (L := L) fork hLb wf fp al hL hM (by omega) (by decide) (by rw [startSize])
      (by simp) (by omega)) RetW.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, m1', _, fe, sa1, eq1, room1, flo, fhi, _⟩ :=
    planRun (n := 0) fork ⟨wf, fp, by decide, by norm_num⟩ run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  have hm := St.memory_inj eq1
  subst hx hm
  have cm1 := calc_mono af1.cap
  have fr : mword m1 64 = Nat.toB256 fe := room1.free
  have big : 96 ≤ m1.size := by have := af1.grow; rw [startSize] at this; omega
  rw [← toBytes_toB256]
  exact returnWord rfl fork hLb room1.wf fr af1.al hL af1.cap (by omega) room1.low big (by simp)
    (by omega)

/-- `era()` returns 1 while the stored era is 0 (no reset yet), else the
stored era. -/
theorem era (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (sel : cdw s 0 / 2^224 = eraSelector) (gas : 2600 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (eraWord (sto b s.currentTarget))) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine readView (k := 235) (cost := 91) (f := t_019e_c235) image fresh fork value lo hi sel
    (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_019e_c235
  fpay 20
  fwalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl
    (era_fwd fork (by simp) (by omega)) Leaf1.ret fun D q run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := q
  cases e1
  obtain ⟨a, g, sa, e⟩ := eraRun fork run
  have hx := (List.cons.inj (St.stack_inj e)).1
  subst hx
  obtain ⟨L, hL256⟩ : ∃ L, L = 256 := ⟨_, rfl⟩
  obtain ⟨wf, fp, al, hLb, hL, hM, k256, k96, sz⟩ := startFacts hL256
  have hcm := calc_mono hM
  have ew := eraWord_pos (sto b s.currentTarget)
  unfold t_01a6_c235
  fpay 30
  fwalk 2
  rdfp
  fwalk 5
  wr (128)
  fpay 20
  fwalk 2
  refine returnFrom (g := t_01bb_c235) (f := 128) (e := 160) rfl (by wv) fp al (by decide) (by decide)
    (by omega) (by omega) (by simp) (by omega) ?_
  rw [show 160 - 128 = 32 by rfl, read_word, vk, lit_eq _ (by decide), and_eq, toBytes_toB256]
  have hm : Bytes.toNat [255, 255, 255, 255, 255, 255, 255, 255] = 18446744073709551615 := by decide
  rw [hm, Nat.mod_eq_of_lt (show eraWord (sto b s.currentTarget) < 2^256 by omega),
    show (18446744073709551615 : Nat) % 2^256 = 18446744073709551615 by norm_num, and_64,
    Nat.mod_eq_of_lt ew.2]

end Blanc.Lift.FlatSafeOwner.Views
