import FlatV.CatalogRetire
import FlatV.ConfigEnableWrite
import FlatV.LiveSurvival

/-! The enable branch of `configure`, forward: the target is not yet admitted
in this era (164) and its profile is present (117, 131); then `_keep(id, p)`
(117, 118), `era()` (112) and `status[id].admitted = era()`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Presence survives a state with the same storage whose accounts with code
keep their code, when a built-in profile's dependency has code. -/
theorem PresentFor.kept {u : Devm} {id : Nat} {q : Flat.Storage.Profile} (p : PresentFor b id q)
    (dep : builtinCode id ≠ 0 → (b.getCode (Nat.toB256 q.dependency).toAdr).toList ≠ [])
    (code : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) : PresentFor u id q := by
  unfold PresentFor ProfilePresent at p ⊢
  rcases p with ⟨bc, h⟩ | ⟨bc, ad, ah, d⟩
  · have ne := dep bc
    exact Or.inl ⟨bc, by rw [extHash_kept ne (code _ ne)]; exact h⟩
  · obtain ⟨pa, ea⟩ := plain_kept ad code
    refine Or.inr ⟨bc, pa, by rw [ea]; exact ah, ?_⟩
    rcases d with absent | ⟨nz, pd, hd⟩
    · exact Or.inl absent
    · obtain ⟨pd', ed⟩ := plain_kept pd code
      exact Or.inr ⟨nz, pd', by rw [ed]; exact hd⟩

/-- From the branch on `enable` (true) to join 4: the guard
`_admitted(id) || !_present(id, p)` is false. -/
theorem guard {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (shape : ConfigShape s)
    (fresh : ¬ admittedFlag (sto b s.currentTarget) (Config.targetId s))
    (present : PresentFor b (Config.targetId s) (Config.proposed s))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 192 ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (sz : 96 ≤ M.size) (room : S.length ≤ 2)
    (gas : 30000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ a m g, a.state = b.state → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 30000 →
      Reaches prog s (St a (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) m g) t_058d_c4 P) :
    Reaches prog s (St b (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) M G) t_052e_c107 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have hid : Config.targetId s < 2^256 := Config.targetId_lt s
  have hl := shape.size
  have hh := shape.head
  unfold bodyStack t_052e_c107
  fpay 27
  swalk 3
  refine Reaches.callRet (j := 164) (g := t_1899_c164) rfl
    (admitted_fwd (L := M.size) fork rfl wf fp al sz (by slen) (by omega)) Scr1.ret fun D r run => ?_
  obtain ⟨a1, x1, m1, g1, e1, sz1, sc1, hg1⟩ := r
  cases e1
  obtain ⟨a1', m1', g1', st1, _, eq1⟩ := admittedRun fork hid wf run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sa1 : a1.state = b.state := (St.state_inj eq1).trans st1
  rw [ite_eq_right fresh] at hx1
  subst hx1
  clear eq1
  have fp1 : mword m1 64 = Nat.toB256 f := (sc1.same 64 (by omega)).trans fp
  have wf1 := sc1.wf
  have cm1 : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have wf := wf1
  have fp := fp1
  have al : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM : m1.size + 192 ≤ L := by rw [sz1]; exact hM
  have fin : f ≤ m1.size := by rw [sz1]; exact fin
  have hcm := calc_mono (show m1.size ≤ L by omega)
  try unfold t_0536_c107
  fpay 27
  swalk 3
  refine Reaches.branchTo_cases (g := t_0556_c4) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    revert h
    decide
  try unfold t_053c_c107
  fpay 52
  cwalk 12
  try onorm
  refine Reaches.callRet (j := 117) (g := t_43aa_c117) rfl
    (copy (n := s.data.length) fork (by rw [← toB256_mod]; congr 1; omega) hl (by omega)
      shape.adapter shape.dependency shape.oneTime hLb wf fp al hL (by omega) (by omega) lo fin (by slen)
      (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨mm2, gg2, eq2, room2, keep2, at2, -⟩ := Config.copy (n := 0) ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have hm2 := St.memory_inj eq2
  have sa2 : b2.state = b.state := (St.state_inj eq2).trans sa1
  rw [← hm2] at room2 keep2 at2
  subst hx2
  clear eq2
  have fp2 : mword m2 64 = Nat.toB256 (f + 192) := room2.free
  have cap2 := af2.cap
  have gr2 := af2.grow
  have cm2 := calc_mono cap2
  have fin2 : f + 192 ≤ m2.size := by
    have h := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af2.wf
  have fp := fp2
  have al := af2.al
  have hM := cap2
  have hcm := calc_mono hM
  try unfold t_054f_c107
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 131) (g := t_1905_c131) rfl
    (present131_fwd (L := m2.size) fork rfl (by omega) wf fp al (by omega) (by omega) (by slen) (by omega))
    Scr1.ret fun D r run => ?_
  obtain ⟨a3, x3, m3, g3, e3, sz3, sc3, hg3⟩ := r
  cases e3
  obtain ⟨a3', m3', g3', st3, _, eq3⟩ := presentIdRun fork hid wf at2 run
  clear run
  have hx3 := (List.cons.inj (St.stack_inj eq3)).1
  have sa3 : a3.state = b.state := (St.state_inj eq3).trans (st3.trans sa2)
  rw [ite_eq_left ((PresentFor.state sa2 _ _).mpr present)] at hx3
  subst hx3
  clear eq3
  have fp3 : mword m3 64 = Nat.toB256 (f + 192) := (sc3.same 64 (by omega)).trans fp
  have wf := sc3.wf
  have fp := fp3
  have al : m3.size % 32 = 0 := by rw [sz3]; exact al
  have hM : m3.size ≤ L := by rw [sz3]; exact hM
  have cm3 : calculateMemoryGasCost m3.size = calculateMemoryGasCost m2.size := by rw [sz3]
  have hcm := calc_mono hM
  try unfold t_0554_c107
  fpay 31
  swalk 2
  try unfold t_0556_c4
  swalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_058d_c4
  exact k _ _ _ sa3 (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)

/-- Join 4: `_keep(id, p)`, `era()` and `status[id].admitted = era()`, then the
common tail. -/
theorem enableWrite {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (shape : ConfigShape s)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 192 ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (sz : 96 ≤ M.size) (room : S.length ≤ 2)
    (gas : 200000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ u m g, sto u s.currentTarget =
        Config.wrEnable (Config.proposed s) (Config.targetId s) (sto b s.currentTarget) →
      (∀ x, u.getCode x = b.getCode x) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 200000 →
      Reaches prog s (St u (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) m g) t_0635_c5 P) :
    Reaches prog s (St b (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) M G) t_058d_c4 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have hid : Config.targetId s < 2^256 := Config.targetId_lt s
  have hl := shape.size
  have hh := shape.head
  unfold bodyStack t_058d_c4
  fpay 51
  cwalk 12
  try onorm
  refine Reaches.callRet (j := 117) (g := t_43aa_c117) rfl
    (copy (n := s.data.length) fork (by rw [← toB256_mod]; congr 1; omega) hl (by omega)
      shape.adapter shape.dependency shape.oneTime hLb wf fp al hL (by omega) (by omega) lo fin (by slen)
      (by omega)) Ret1.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  obtain ⟨mm2, gg2, eq2, room2, keep2, at2, -⟩ := Config.copy (n := 0) ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have hm2 := St.memory_inj eq2
  have sa2 : b2.state = b.state := St.state_inj eq2
  rw [← hm2] at room2 keep2 at2
  subst hx2
  clear eq2
  have fp2 : mword m2 64 = Nat.toB256 (f + 192) := room2.free
  have cap2 := af2.cap
  have gr2 := af2.grow
  have cm2 := calc_mono cap2
  have fin2 : f + 192 ≤ m2.size := by
    have h := af2.fin
    rw [fp2, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af2.wf
  have fp := fp2
  have al := af2.al
  have hM := cap2
  have hcm := calc_mono hM
  try unfold t_05a0_c4
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 118) (g := t_194f_c118) rfl
    (storeProfile (L := m2.size) fork hstatic rfl (by omega) wf fp al (by omega) (by omega) (by slen) (by omega))
    Scr0.ret fun D r run => ?_
  obtain ⟨b5, m5, g5, e5, sz5, sc5, hg5⟩ := r
  cases e5
  obtain ⟨u5, mm5, gg5, eq5, -, -, cu5, su5⟩ := Config.writeProfile fork hid wf at2 run
  clear run
  have sb5 : b5.state = u5.state := St.state_inj eq5
  clear eq5
  have fp5 : mword m5 64 = Nat.toB256 (f + 192) := (sc5.same 64 (by omega)).trans fp
  have wf := sc5.wf
  have fp := fp5
  have al : m5.size % 32 = 0 := by rw [sz5]; exact al
  have hM : m5.size ≤ L := by rw [sz5]; exact hM
  have cm5 : calculateMemoryGasCost m5.size = calculateMemoryGasCost m2.size := by rw [sz5]
  have hcm := calc_mono hM
  try unfold t_05a5_c4
  fpay 25
  swalk 3
  refine Reaches.callRet (j := 112) (g := t_03e4_c112) rfl (era_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D r run => ?_
  obtain ⟨b6, x6, g6, e6, hg6⟩ := r
  cases e6
  obtain ⟨a6, g6', sa6, eq6⟩ := eraRun fork run
  clear run
  have hx6 := (List.cons.inj (St.stack_inj eq6)).1
  have sb6 : b6.state = b5.state := (St.state_inj eq6).trans sa6
  subst hx6
  clear eq6
  have so6 : sto b6 s.currentTarget =
      Config.keep (Config.proposed s) (Config.targetId s) (sto b s.currentTarget) := by
    rw [sto_state (sb6.trans sb5), su5, sto_state sa2]
  have ew := eraWord_pos (sto b5 s.currentTarget)
  rw [sto_state sb5, su5, sto_state sa2] at ew
  try unfold t_05ad_c4
  fpay 19
  swalk 4
  wr (0)
  have v0 := vk
  fpay 16
  swalk 2
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 61
  swalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  swalk 1
  sl
  rw [getStorVal_eq_sto, so6, sto_state sb5, su5, sto_state sa2]
  fpay 46
  swalk 12
  have e64 : 18446744073709551615 &&& eraWord (Config.keep (Config.proposed s) (Config.targetId s)
      (sto b s.currentTarget)) = eraWord (Config.keep (Config.proposed s) (Config.targetId s)
      (sto b s.currentTarget)) := by
    rw [Nat.and_comm, and_64, Nat.mod_eq_of_lt ew.2]
  have mask : 115792089237316195423570985008687907853269984665640564039439137263839420088320 =
      (2^(256-64)-1)*2^64 := by decide
  have kl : Config.keep (Config.proposed s) (Config.targetId s) (sto b s.currentTarget)
      (mapSlot (Config.targetId s) 5) < 2^256 := by
    rw [← so6]
    exact sto_lt ..
  refine Reaches.second_eq' (y := Nat.toB256 (Config.put 0 64
    (Config.keep (Config.proposed s) (Config.targetId s) (sto b s.currentTarget) (mapSlot (Config.targetId s) 5))
    (eraWord (Config.keep (Config.proposed s) (Config.targetId s) (sto b s.currentTarget))))) ?_ ?_
  · onorm
    rw [e64, Config.packLow kl ew.2 (by decide) mask]
  refine Reaches.sstore fork hstatic (by omega) fun g7 _ _ => ?_
  fpay 39
  swalk 1
  refine Reaches.jump (g := t_0635_c5) rfl ?_
  refine k _ _ _ ?_ ?_ (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)
  · funext j
    rw [sto_afterSstore, sto_afterSload, so6,
      Nat.mod_eq_of_lt (Config.put_lt kl ew.2 (by decide : 0 + 64 ≤ 256))]
    rfl
  · intro x
    rw [afterSstore_getCode, afterSload_getCode, code_eq_of_state (sb6.trans sb5), cu5,
      code_eq_of_state sa2]

end Blanc.Lift.FlatSafeOwner.Live.Catalog
