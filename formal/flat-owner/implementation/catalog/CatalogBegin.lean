import FlatV.CatalogWrite
import FlatV.LiveRetireCheck
import FlatV.ConfigGate

/-! `configure`'s body (entry 107) up to the profile gate, forward: the
issuer is a manager (119), the block time is not after the signed deadline
(88, 168), the calldata profile is copied (117) and hashed (183), and the
target's status word has no retirement mark. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 9000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The body's stack from the decoder: survivor, the start of `Signed`, the
enable flag, the profile's start and the signer. -/
abbrev bodyStack (s : Sevm) (tag : B256) (S : List B256) : List B256 :=
  Nat.toB256 (cdw s 292) :: Nat.toB256 (Config.configSigned s) :: Nat.toB256 (cdw s 228) :: Nat.toB256 36 ::
    Nat.toB256 (cdw s 4) :: tag :: S

theorem begin {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : ConfigShape s)
    (gh : GenesisHashes s b) (mgr : Manager s b (Nat.toB256 (cdw s 4)))
    (now : s.benvStat.time.toNat ≤ Config.configDeadline s)
    (unretired : sto b s.currentTarget (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 1280 ≤ L) (hf : f + 4736 ≤ L) (lo : 128 ≤ f) (sz : 96 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 90000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.state = b.state → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 90000 →
      Reaches prog s (St a (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) m g) t_04f4_c107 P) :
    Reaches prog s (St b (bodyStack s tag S) M G) t_0467_c107 P := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono (show M.size ≤ L by omega)
  have hl := shape.size
  have hh := shape.head
  have hst := shape.struct
  have dl := shape.deadline
  have hsp : Config.configSigned s < 2^64 := by omega
  obtain ⟨K, hK⟩ : ∃ K, L = K + 512 := ⟨L - 512, by omega⟩
  have cK := calc_mono (show K ≤ L by omega)
  unfold bodyStack t_0467_c107
  fpay 28
  swalk 4
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd (L := K) fork shape.signer gh mgr (by omega) wf fp al (by omega) (by omega) (by omega) lo sz
      (by slen) (by omega)) Ret0.ret fun D r run => ?_
  obtain ⟨b1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨_, a1, m1', g1', fe1, sa1, eq1, room1, flo1, fhi1, keep1⟩ :=
    manager_check (n := 0) fork shape.signer ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hm1 := St.memory_inj eq1
  rw [← hm1] at room1 keep1
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1
  have fp1 : mword m1 64 = Nat.toB256 fe1 := room1.free
  have fin1 : fe1 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by have := room1.high; omega)] at h
    exact h
  have cap1 := af1.cap
  have gr1 := af1.grow
  have cm1 := calc_mono cap1
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_0470_c107
  fpay 40
  swalk 8
  try onorm
  refine Reaches.callRet (j := 88) (g := t_4210_c88) rfl
    (deadline_fwd (a := Config.configSigned s) hsp dl fork (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨b2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2, dlw⟩ := deadlineArg run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sb2 : b2.state = b1.state := St.state_inj eq2
  subst hx2
  clear eq2
  try unfold t_0480_c107
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 168) (g := t_16b2_c168) rfl
    (current_fwd fork (by rw [Nat.mod_eq_of_lt dlw]; exact now)
      (by slen) (by omega)) Leaf0.ret fun D r run => ?_
  obtain ⟨b3, g3, e3, hg3⟩ := r
  cases e3
  obtain ⟨g3', eq3, _⟩ := currentRun run
  clear run
  have sb3 : b3.state = b.state := (St.state_inj eq3).trans (sb2.trans sb1)
  clear eq3
  try unfold t_0485_c107
  fpay 50
  cwalk 12
  try onorm
  refine Reaches.callRet (j := 117) (g := t_43aa_c117) rfl
    (copy (n := s.data.length) fork (by apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega) hl (by omega)
      shape.adapter shape.dependency shape.oneTime hLb wf fp al hL hM (by omega) (by omega) fin1 (by slen)
      (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b4, x4, m4, g4, e4, af4, hg4⟩ := r
  cases e4
  obtain ⟨mm4, gg4, eq4, room4, keep4, at4, -⟩ := Config.copy (n := 0) ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have hx4 := (List.cons.inj (St.stack_inj eq4)).1
  have hm4 := St.memory_inj eq4
  have sb4 : b4.state = b3.state := St.state_inj eq4
  rw [← hm4] at room4 keep4 at4
  subst hx4
  clear eq4
  have fp4 : mword m4 64 = Nat.toB256 (fe1 + 192) := room4.free
  have cap4 := af4.cap
  have gr4 := af4.grow
  have cm4 := calc_mono cap4
  have fin4 : fe1 + 192 ≤ m4.size := by
    have h := af4.fin
    rw [fp4, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af4.wf
  have fp := fp4
  have al := af4.al
  have hM := cap4
  have hcm := calc_mono hM
  try unfold t_0498_c107
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 183) (g := t_16f9_c183) rfl
    (hash (p := fe1) fork hLb wf fp al hL hM (by omega) (by omega) fin4 (by omega) (by slen) (by omega))
    Ret1.ret fun D r run => ?_
  obtain ⟨b5, x5, m5, g5, e5, af5, hg5⟩ := r
  cases e5
  obtain ⟨mm5, gg5, eq5, room5, keep5⟩ := Config.hash (n := 0) ⟨wf, fp, by omega, by omega⟩ (le_refl _) at4 run
  clear run
  have hx5 := (List.cons.inj (St.stack_inj eq5)).1
  have hm5 := St.memory_inj eq5
  have sb5 : b5.state = b4.state := St.state_inj eq5
  rw [← hm5] at room5 keep5
  subst hx5
  clear eq5
  have sb : b5.state = b.state := sb5.trans (sb4.trans sb3)
  have fp5 : mword m5 64 = Nat.toB256 (fe1 + 192 + 256) := room5.free
  have fin5 : fe1 + 192 + 256 ≤ m5.size := by
    have h := af5.fin
    rw [fp5, toNat_toB256', Nat.mod_eq_of_lt (by have := room5.high; omega)] at h
    exact h
  have cap5 := af5.cap
  have gr5 := af5.grow
  have cm5 := calc_mono cap5
  have wf := af5.wf
  have fp := fp5
  have al := af5.al
  have hM := cap5
  have hcm := calc_mono hM
  try unfold t_049d_c107
  fpay 19
  swalk 4
  wr (0)
  have v0 := vk
  fpay 16
  swalk 2
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 58
  swalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  sl
  rw [getStorVal_eq_sto, sto_state sb]
  fpay 51
  fwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    onorm at h
    simp only [mask8] at h
    unfold Config.targetId at unretired
    omega
  try unfold t_04f4_c107
  refine k _ _ _ ((loadState _ _ _).trans sb) (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) ?_
  clear unretired now dlw dl hsp
  omega

end Blanc.Lift.FlatSafeOwner.Live.Catalog
