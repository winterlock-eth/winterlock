import FlatV.LiveRetireCheck
import FlatV.LiveHead
import FlatV.RetireStores
import FlatV.RetireRows

/-! `retireGroup`'s body after the verifier's answer, forward: `era()` (112),
`_head(e, group)` (172), the checked increment (173), the two head stores,
`_manager(survivor)` (119) and `emit GroupRetired(group, epoch)`. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem sto_afterSstore_ne (sevm : Sevm) (b : Devm) (key : Nat) (v : B256) (k : Nat)
    (h : k % 2^256 ≠ key % 2^256) :
    sto (afterSstore sevm b (Nat.toB256 key) v) sevm.currentTarget k = sto b sevm.currentTarget k := by
  rw [← toB256_toNat v, sto_afterSstore]
  split
  · exact absurd ‹_› h
  · rfl

set_option hygiene false in
/-- A masked word `0xff..ff (8 bytes) & x` with `x < 2^64`. -/
macro "m64" : tactic => `(tactic| (onorm <;> (try simp only [and64l, mask64, and_64, Nat.reducePow]) <;>
  first | rfl | (congr 1; omega)))

/-- From the verifier's answer to the call `_manager(survivor)`: `era()`,
`_head(e, group)`, `epoch + 1` and the stores `groups[e][group] = Head(0, epoch + 1, 0)`.
Storage changes only in the head's two words; code does not change. -/
theorem retireHead_fwd {survivor sp group signer f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (hg : group < 2^64)
    (ngh : ¬ (eraWord (sto b s.currentTarget) = 1 ∧ group = 0))
    (nowrap : sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) group + 1) % 2^64 + 1 < 2^64)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 4608 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 64000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ (u : Devm) (m : Mem) (g : Nat) (d tg n e : B256),
      (∀ i, Apart (headSlot (eraWord (sto b s.currentTarget)) group) i →
        sto u s.currentTarget i = sto b s.currentTarget i) →
      (∀ x, u.getCode x = b.getCode x) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 64000 →
      Reaches prog s (St u (d :: Nat.toB256 survivor :: tg :: n :: e :: Nat.toB256 survivor :: Nat.toB256 sp ::
        Nat.toB256 group :: Nat.toB256 signer :: tag :: S) m (g + 8)) (.callNext 119 t_0eb6_c93) P) :
    Reaches prog s (St b (Nat.toB256 survivor :: Nat.toB256 sp :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0df8_c93 P := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have ew := eraWord_pos (sto b s.currentTarget)
  unfold t_0df8_c93
  fpay 27
  swalk 4
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D r run => ?_
  obtain ⟨b1, x1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨a1, g1', sa1, eq1⟩ := eraRun fork run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  subst hx1
  clear eq1
  try unfold t_0e01_c93
  fpay 38
  swalk 8
  refine Reaches.callRet (j := 172) (g := t_21b3_c172) rfl
    (head_fwd (L := L) fork ew.2 hg ngh hLb wf fp al hL hM (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨a2, mm2, gg2, hp, fe2, sa2, eq2, hin, room2, flo2, fhi2, keep2⟩ :=
    headRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ ew.2 hg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have hm2 := St.memory_inj eq2
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans (sa2.trans sb1)
  subst hx2
  rw [← hm2] at hin room2 keep2
  clear eq2
  have ep : mword m2 (hp + 32) = Nat.toB256
      (sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) group + 1) % 2^64) := by
    rw [hin.epoch, headWords_epoch, sto_state sb1]
  have hpl := hin.lo
  have hph := hin.hi
  have fp2 : mword m2 64 = Nat.toB256 fe2 := room2.free
  have fin2 : fe2 ≤ m2.size := by
    have h := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af2.wf
  have fp := fp2
  have al := af2.al
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  try unfold t_0e0e_c93
  fpay 40
  swalk 3
  rd (hp + 32)
  rw [ep]
  swalk 4
  refine Reaches.second_eq' (y := Nat.toB256 1) rfl ?_
  refine Reaches.callRet (j := 173) (g := t_45df_c173) rfl
    (add_fwd (x := 1) (y := sto b s.currentTarget (headSlot (eraWord (sto b s.currentTarget)) group + 1) % 2^64)
      (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b3, x3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨g3', eq3, -⟩ := addRun run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans sb2
  subst hx3
  clear eq3
  -- the head word stores
  try unfold t_0e1d_c93
  fpay 32
  swalk 3
  rdfp
  swalk 4
  wrfp (fe2 + 96)
  fpay 18
  swalk 3
  wr (fe2)
  fpay 40
  swalk 10
  wr (fe2 + 32)
  fpay 25
  swalk 5
  wr (fe2 + 64)
  fpay 22
  swalk 4
  try rw [zero_b256]
  wr (0)
  have v0 : mword Mw 0 = Nat.toB256 (eraWord (sto b s.currentTarget)) := vk.trans (by m64)
  fpay 16
  swalk 2
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 2 := vk.trans (by wv)
  fpay 70
  swalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  swalk 4
  wr (0)
  have w0 : mword Mw 0 = Nat.toB256 group := vk.trans (by m64)
  fpay 16
  swalk 2
  wr (32)
  carry w0 0
  have w32 : mword Mw 32 = Nat.toB256 (mapSlot (eraWord (sto b s.currentTarget)) 2) := vk
  fpay 70
  swalk 3
  kc (0) 64 42
  rw [kec_words w0 w32]
  swalk 1
  rd (fe2)
  swalk 1
  refine Reaches.sstore fork hstatic (by omega) fun g5 _ _ => ?_
  fpay 31
  swalk 1
  rd (fe2 + 32)
  swalk 4
  refine Reaches.top_eq (y := Nat.toB256 (headSlot (eraWord (sto b s.currentTarget)) group + 1))
    (by unfold headSlot; onorm) ?_
  swalk 1
  sl
  fpay 81
  swalk 1
  rd (fe2 + 64)
  swalk 21
  refine Reaches.sstore fork hstatic (by omega) fun g6 _ _ => ?_
  fpay 32
  swalk 5
  refine k _ _ _ _ _ _ _ ?_ ?_ (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)
  · intro i ap
    have ap1 : i % 2^256 ≠ mapSlot group (mapSlot (eraWord (sto b s.currentTarget)) 2) % 2^256 := ap.1
    rw [sto_afterSstore_ne _ _ _ _ _ ap.2, sto_afterSload, sto_afterSstore_ne _ _ _ _ _ ap1, sto_state sb3]
  · intro x
    simp only [afterSstore_getCode, afterSload_getCode]
    exact code_eq_of_state sb3 x

/-- `_manager(survivor)`, then `emit GroupRetired(group, epoch)` and the return. -/
theorem retireEmit_fwd {survivor sp group signer f L : Nat} {d tg n e : B256} {u : Devm}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (hv : survivor < 2^128)
    (gh : GenesisHashes s u) (mgr : Manager s u (Nat.toB256 survivor))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 768 ≤ L) (hf : f + 9216 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St u (d :: Nat.toB256 survivor :: tg :: n :: e :: Nat.toB256 survivor :: Nat.toB256 sp ::
      Nat.toB256 group :: Nat.toB256 signer :: tag :: S) M (G + 8)) (.callNext 119 t_0eb6_c93)
      (Ret0 L 72008 M S (G + 8)) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have cl : gLog + gLogdata * 32 + gLogtopic * 2 = 1381 := by decide
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd (L := L) fork hv gh mgr hLb wf fp al hL hM (by omega) lo (by omega) (by slen) (by omega)) Ret0.ret
    fun D r run => ?_
  obtain ⟨b1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨_, a1, mm1, gg1, fe1, sa1, eq1, room1, flo1, fhi1, keep1⟩ :=
    manager_check (n := 0) fork hv ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hm1 := St.memory_inj eq1
  rw [← hm1] at room1 keep1
  clear eq1
  unfold managerSpace at fhi1
  have fp1 : mword m1 64 = Nat.toB256 fe1 := room1.free
  have fin1 : fe1 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono hM
  try unfold t_0eb6_c93
  fpay 32
  swalk 2
  rdfp
  swalk 5
  wr (fe1)
  fpay 61
  swalk 8
  refine Reaches.jump (g := t_0672_c6) rfl ?_
  try unfold t_0672_c6
  swalk 2
  rdfp
  swalk 4
  refine Reaches.log2P (i' := fe1) (sz' := 32) hstatic (by first | omega | (onorm <;> omega))
    (by first | (onorm <;> omega) | onorm) al (by omega)
    (by omega) fun g7 eq7 => ?_
  fpay 30
  swalk 6
  exact Reaches.ret ⟨_, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
