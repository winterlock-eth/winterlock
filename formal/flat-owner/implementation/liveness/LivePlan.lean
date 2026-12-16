import FlatV.LiveDispatch
import FlatV.LiveWalk

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b : Devm} {G : Nat} {S : List B256} {M : Mem} {tag : B256} {P : Outcome → Prop}

/-- `_genesisMaterial()` (entry 142): the size of the running account's
code, and when it is 77 bytes a copy of its last 32 bytes into word 0.
Any word from byte 32 on is unchanged. -/
theorem materialRun {n : Nat} (fork : CoveredFork s.benvStat.fork) (size : M.size = n)
    (h32 : n % 32 = 0) (big : 32 ≤ n) (len : S.length ≤ 48) (gas : 2800 ≤ G)
    (tail : ∀ (u : Devm) (v : B256) (m : Mem) (g : Nat), u.state = b.state → m.size = n →
      (Mem.Wf M → Mem.Wf m) → (Mem.Wf M → ∀ i, 32 ≤ i → mword m i = mword M i) → G ≤ g + 2800 →
      P (.returned (St u (v :: S) m g))) :
    Reaches prog s (St b (tag :: S) M G) t_13e9_c142 P := by
  have push := fork.rules_push0
  unfold t_13e9_c142
  fpay 8
  fwalk 4
  refine Reaches.extcodesize fork (by wroom) (by omega) fun g1 _ _ => ?_
  fpay 6
  fwalk 2
  fpay 10
  refine Reaches.branchTo_cases rfl (fun _ => ?_) (fun _ => ?_)
  · unfold t_13f4_c142
    fpay 10
    fwalk 4
    fpay 103
    fby rx_extcodecopyC fork size h32 (by onorm; omega)
      (by rw [access_again]; onorm; rfl)
    fpay 4
    fwalk 2
    fpay 3
    fby rx_mloadN rfl (by rw [Mem.size_write_of_size size h32 (bytesSliceD_length _ _ _ _),
      memExtSize_of_le h32 (by onorm; omega)]) h32 (by onorm; omega) rfl (by wroom)
    fpay 3
    fwalk 1
    fpay 8
    refine Reaches.ret (tail _ _ _ _ ?_ ?_ ?_ ?_ (by omega))
    · rw [temporalAccountAccessBase_state,temporalAccountAccessBase_state]
    · rw [Mem.size_write_of_size size h32 (bytesSliceD_length _ _ _ _),
        memExtSize_of_le h32 (by onorm; omega)]
    · exact fun wf => wf.write _ _
    · intro wf i hi
      unfold mword
      rw [read_write_disj wf (.inr (by rw [bytesSliceD_length]; onorm; omega))]
  · unfold t_03fd_c2
    fpay 12
    fwalk 2
    exact Reaches.ret (tail _ _ _ _ (temporalAccountAccessBase_state _ _) size id (fun _ _ _ => rfl)
      (by omega))

/-- `_genesisPlan(material)` (entry 185 and the encoder tail, entry 24) on
the memory a getter starts with: the plan is laid out at 128 and encoded
at 256; the free pointer ends at 416. -/
theorem genesisPlanRun {v : B256} (fork : CoveredFork s.benvStat.fork) (size : M.size = 96) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 128) (len : S.length ≤ 40) (gas : 400 ≤ G)
    (tail : ∀ (h : B256) (m : Mem) (g : Nat), m.size = 416 → Mem.Wf m →
      mword m 64 = Nat.toB256 416 → G ≤ g + 400 → P (.returned (St b (h :: S) m g))) :
    Reaches prog s (St b (v :: tag :: S) M G) t_1400_c185 P := by
  have push := fork.rules_push0
  unfold t_1400_c185
  fpay 7
  fwalk 3
  fpay 3
  mr 64 96
  rw [fp]
  fpay 15
  fwalk 5
  fpay 3
  mw 64 96 96 3
  intro m1 s1 w1 a1 k1
  have f1 := w1 wf
  fpay 9
  fwalk 3
  fpay 9
  mw 128 96 160 9
  intro m2 s2 w2 a2 k2
  have f2 := w2 f1
  fpay 20
  fwalk 7
  fpay 6
  mw 160 160 192 6
  intro m3 s3 w3 a3 k3
  have f3 := w3 f2
  fpay 18
  fwalk 6
  fpay 6
  mw 192 192 224 6
  intro m4 s4 w4 a4 k4
  have f4 := w4 f3
  fpay 18
  fwalk 6
  fpay 6
  mw 224 224 256 6
  intro m5 s5 w5 a5 k5
  have f5 := w5 f4
  fpay 3
  fwalk 1
  fpay 3
  mr 64 256
  rw [k5 f4 64 (by omega),k4 f3 64 (by omega),k3 f2 64 (by omega),k2 f1 64 (by omega),a1 wf]
  fpay 18
  fwalk 6
  fpay 9
  mw 288 256 320 9
  intro m6 s6 w6 a6 k6
  have f6 := w6 f5
  fpay 3
  fwalk 1
  fpay 3
  mr 160 320
  fpay 24
  fwalk 8
  fpay 6
  mw 320 320 352 6
  intro m7 s7 w7 a7 k7
  have f7 := w7 f6
  fpay 3
  fwalk 1
  fpay 3
  mr 192 352
  fpay 18
  fwalk 6
  fpay 6
  mw 352 352 384 6
  intro m8 s8 w8 a8 k8
  have f8 := w8 f7
  fpay 3
  mr 224 384
  fpay 9
  fwalk 3
  fpay 6
  mw 384 384 416 6
  intro m9 s9 w9 a9 k9
  have f9 := w9 f8
  fpay 9
  fwalk 3
  unfold t_147f_c24
  fpay 4
  fwalk 2
  fpay 3
  mr 64 416
  rw [k9 f8 64 (by omega),k8 f7 64 (by omega),k7 f6 64 (by omega),k6 f5 64 (by omega),
    k5 f4 64 (by omega),k4 f3 64 (by omega),k3 f2 64 (by omega),k2 f1 64 (by omega),a1 wf]
  fpay 18
  fwalk 6
  fpay 3
  mw 256 416 416 3
  intro m10 s10 w10 a10 k10
  have f10 := w10 f9
  fpay 6
  fwalk 2
  fpay 3
  mw 64 416 416 3
  intro m11 s11 w11 a11 k11
  have f11 := w11 f10
  fpay 3
  fwalk 1
  fpay 3
  mr 256 416
  rw [k11 f10 256 (by omega),a10 f9]
  fpay 9
  fwalk 3
  fpay 54
  refine Reaches.keccak (i' := 288) (sz' := 128) (n := 416) (c := 54) rfl rfl s11 (by decide) (by decide)
    (by decide) (by wroom) ?_
  fpay 13
  fwalk 5
  fpay 8
  refine Reaches.ret (tail _ _ _ s11 f11 ?_ (by omega))
  rw [a11 f10]
  rfl

/-- `planHash()` (entry 113): the stored plan hash when `_era` is set,
otherwise the genesis plan computed from the member's code. -/
theorem planBody (fork : CoveredFork s.benvStat.fork) (size : M.size = 96) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 128) (len : S.length ≤ 30) (gas : 5400 ≤ G)
    (tail : ∀ (u : Devm) (h : B256) (m : Mem) (g : Nat), Mem.Wf m →
      ((m.size = 96 ∧ mword m 64 = Nat.toB256 128) ∨ (m.size = 416 ∧ mword m 64 = Nat.toB256 416)) →
      G ≤ g + 5400 → P (.returned (St u (h :: S) m g))) :
    Reaches prog s (St b (tag :: S) M G) t_0400_c113 P := by
  have push := fork.rules_push0
  unfold t_0400_c113
  fpay 6
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun g1 _ _ => ?_
  fpay 12
  fwalk 4
  fpay 10
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · unfold t_0413_c113
    fpay 5
    fwalk 2
    refine Reaches.sload fork (by omega) (by wroom) fun g2 _ _ => ?_
    fpay 3
    fwalk 1
    fpay 8
    exact Reaches.ret (tail _ _ _ _ wf (.inl ⟨size,fp⟩) (by omega))
  · unfold t_0419_c113
    fpay 10
    fwalk 4
    fpay 8
    refine Reaches.call (Q := fun D => ∃ u v m g, D = St u (v :: _) m g ∧ m.size = 96 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 128 ∧ g1 - 4 - 30 - 8 ≤ g + 2800) rfl
      (materialRun fork size (by decide) (by decide) (by simp only [List.length_cons]; omega) (by omega)
        fun u v m g _ sz wf' keep le => ⟨_, rfl, u, v, m, g, rfl, sz, wf' wf,
          by rw [keep wf 64 (by omega), fp], by omega⟩) ?_
    rintro _ ⟨u, v, m, g, rfl, sz, wf', fp', le⟩
    unfold t_0424_c113
    fpay 4
    fwalk 2
    fpay 8
    refine Reaches.call (Q := fun D => ∃ h m g2, D = St u (h :: _) m g2 ∧ m.size = 416 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 416 ∧ g - 12 ≤ g2 + 400) rfl
      (genesisPlanRun fork sz wf' fp' (by simp only [List.length_cons]; omega) (by omega)
        fun h m g2 sz' wf'' fp'' le' => ⟨_, rfl, h, m, g2, rfl, sz', wf'', fp'', by omega⟩) ?_
    rintro _ ⟨h, m', g', rfl, sz', wf'', fp'', le'⟩
    unfold t_0429_c113
    fpay 9
    fwalk 4
    fpay 8
    exact Reaches.ret (tail _ _ _ _ wf'' (.inr ⟨sz',fp''⟩) (by omega))

/-- The getter's return: the word at the free pointer, then RETURN of that word. -/
private theorem planReturn {v : B256} {n f : Nat} (size : M.size = n) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (aligned : n % 32 = 0) (low : 96 ≤ n) (mid : 96 ≤ f) (af : f % 32 = 0)
    (ext : memExtSize n f 32 = f + 32)
    (cost : 3 + (calculateMemoryGasCost (f + 32) - calculateMemoryGasCost n) ≤ 60)
    (high : f + 32 < 2^256) (len : S.length ≤ 30) (gas : 110 ≤ G) :
    Reaches prog s (St b (v :: S) M G) t_01cc_c236 (fun o => ∃ p, o = .halted p) := by
  unfold t_01cc_c236
  fpay 4
  fwalk 2
  fpay 3
  refine Reaches.mread (i' := 64) (n := n) rfl size aligned (by omega) (by wroom) ?_
  rw [fp]
  fpay 6
  fwalk 2
  refine Reaches.pay _ (cost.trans (by omega)) fun g1 _ => ?_
  refine Reaches.mwrite (i' := f) (n := n) (n' := f + 32) (by onorm) size aligned ext rfl ?_
  intro m1 s1 w1 a1 k1
  fpay 9
  fwalk 3
  fpay 8
  fby rx_jump (fs := prog) (j := 81) (g := t_01bb_c81) rfl
  unfold t_01bb_c81
  fpay 4
  fwalk 2
  fpay 3
  refine Reaches.mread (i' := 64) (n := f + 32) rfl s1 (by omega) (by omega) (by wroom) ?_
  rw [k1 wf 64 (by omega), fp]
  fpay 12
  fwalk 4
  refine Reaches.returnIn (i' := f) (sz' := 32) (n := f + 32) ?_ ?_ s1 (by omega) (by omega)
  · onorm
  · onorm
    omega

/-- Success for the public planHash getter: two cold storage reads in a
later era, or one storage read, the member's code and the genesis plan's
hash in era 1. -/
theorem plan_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (selector : cdw s 0 / 2^224 = 0x14afb633) (gas : 5800 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  refine succeeds (k := 236) (c := 113) (f := t_01c4_c236)
    image fresh fork value lo hi selector (by decide +kernel) rfl (by omega) ?_
  suffices h : Reaches prog s (St b [Nat.toB256 0x14afb633] startMem (b.gasLeft - (113 + 74)))
      t_01c4_c236 (fun o => ∃ p, o = .halted p) by
    obtain ⟨_, ⟨p, rfl⟩, run⟩ := h
    exact ⟨p, run⟩
  have sz : startMem.size = 96 := by unfold startMem; rw [Mem.size_write_word_at]; rfl
  have wf : Mem.Wf startMem := by unfold startMem; mem_disch
  have fp : mword startMem 64 = Nat.toB256 128 := by
    unfold startMem mword
    rw [read_write_word Mem.wf_empty,toB256_toU8_be]
  unfold t_01c4_c236
  fpay 7
  fwalk 3
  fpay 8
  refine Reaches.call (Q := fun D => ∃ u h m g, D = St u (h :: _) m g ∧ Mem.Wf m ∧
      ((m.size = 96 ∧ mword m 64 = Nat.toB256 128) ∨ (m.size = 416 ∧ mword m 64 = Nat.toB256 416)) ∧
      b.gasLeft - (113 + 74) - 15 ≤ g + 5400) rfl
    (planBody fork sz wf fp (by simp only [List.length_cons, List.length_nil]; omega) (by omega)
      fun u h m g wf' cases le => ⟨_, rfl, u, h, m, g, rfl, wf', cases, by omega⟩) ?_
  rintro _ ⟨u, h, m, g, rfl, wf', cases, le⟩
  rcases cases with ⟨sz', fp'⟩ | ⟨sz', fp'⟩
  · exact planReturn sz' wf' fp' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by omega)
  · exact planReturn sz' wf' fp' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live
