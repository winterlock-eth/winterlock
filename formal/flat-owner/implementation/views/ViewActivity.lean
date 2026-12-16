import FlatV.ViewFlags
import FlatV.ViewWalks
import FlatV.RetireGate

/-! `active(id)`. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

def activeSelector : Nat := 0xe26e4cf9

/-- Active exactly when the profile is admitted, not retired, and present:
a built-in profile's pinned verifier has its pinned code hash; a configured
profile's adapter and dependency have the code of their pinned hashes. -/
theorem active (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = activeSelector) (gas : 44000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = boolWord (if Active s b (cdw s 4) then 1 else 0) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 214) (cost := 110) (f := t_03ab_c214) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  have hid := cdw_lt s 4
  unfold t_03ab_c214
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 82) (g := t_4016_c82) rfl (decodeWord fork lo hi (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL1024⟩ : ∃ L, L = 1024 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have hM : startMem.size ≤ L := by rw [startSize]; omega
  have k1 : calculateMemoryGasCost L = 98 := by subst hL1024; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  unfold t_03b9_c214
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 83) (g := t_1010_c83) rfl
    (activeW_fwd (L := L) fork hid hLb wf fp al hL hM (by omega) (by decide) (by rw [startSize])
      (by simp) (by omega)) RetW.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, fe, sa2, eq2, room2, flo, fhi, _⟩ :=
    activeRun (n := 0) fork hid ⟨wf, fp, by decide, by norm_num⟩ run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hm
  have cm2 := calc_mono af2.cap
  have fr : mword m2 64 = Nat.toB256 fe := room2.free
  have big : 96 ≤ m2.size := by have := af2.grow; rw [startSize] at this; omega
  rw [if_congr (Active.state sb1 _) rfl rfl] at hx
  exact returnBool rfl hx fork hLb (by split <;> norm_num) room2.wf fr af2.al hL af2.cap (by omega)
    room2.low big (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
