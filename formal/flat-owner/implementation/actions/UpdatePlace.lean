import FlatV.UpdatePossession
import FlatV.UpdateHistory
import FlatV.UpdateWriteInstall
import FlatV.EditRegister

/-! Join 22 of `edit` (blocks 139d to 13d3): the copy of `next` (132), the
signer's history root (95), the issuer's stamp and profile from its row in
memory, `Registration.fact(Grant, issuer.key.profile)` (135) and
`_install(target, next, root, issuer.stamp, grant fact, acceptance)` (136),
up to join 23. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem installStamp_state {a : Devm} (h : a.state = b.state) (target : Nat) (fields : Nat → Nat)
    (hw : HeadWords) (prior authority acceptance : Nat) :
    Edit.installStamp s a target fields hw prior authority acceptance =
      Edit.installStamp s b target fields hw prior authority acceptance := by
  unfold Edit.installStamp Edit.installContext
  rw [planWord_state h]

set_option maxRecDepth 8192 in
/-- Join 22 for an acceptance `acc` (the possession fact, or 0 for a
one-time tree). The issuer's row `r` is in memory at `x` (key at `y`). The
continuation gets `_install`'s full effect from the state `o` it starts in. -/
theorem place {acc f fe f2 L x y : Nat} {r : RowData} {E : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (shape : EditShape s)
    (gh : GenesisHashes s b) (fits : Edit.Fits s 68)
    (nzh : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0)
    (nzg : Edit.factHash 1 r.id ≠ 0) (hid : r.id < 2^256) (hst : r.stamp < 2^256)
    (inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64)
    (apart : ∀ i, i < 2 → Apart (Edit.installHead (cdw s 36) (sto b s.currentTarget)) i)
    (nzs : Edit.installStamp s b (cdw s 36) (keyWord s 68) (Edit.headOf s b (cdw s 36)) r.stamp
      (Edit.factHash 1 r.id) acc ≠ 0)
    (nzd : Edit.dateHash (Edit.historyOf s b (cdw s 4)) (Edit.installStamp s b (cdw s 36) (keyWord s 68)
      (Edit.headOf s b (cdw s 36)) r.stamp (Edit.factHash 1 r.id) acc) s.benvStat.time.toNat ≠ 0)
    (at1 : RowAt M f fe x y r) (lo : 128 ≤ f) (hfe : fe ≤ f2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f2) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 12000 ≤ L) (hf : f2 + 12000 ≤ L) (fin : f2 ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 320000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ o u m g, o.state = b.state →
      Edit.Installed s o u (cdw s 36) (keyWord s 68) (Edit.historyOf s o (cdw s 4)) r.stamp
        (Edit.factHash 1 r.id) acc → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 320000 →
      Reaches prog s (St u (E :: Nat.toB256 x :: (args s ++ tag :: S)) m g) t_13d5_c23 P) :
    Reaches prog s (St b (Nat.toB256 acc :: E :: Nat.toB256 x :: (args s ++ tag :: S)) M G) t_139d_c22 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have dsz := shape.size
  have hs := shape.signer
  have ht := shape.target
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have cL := calc_mono (show L - 1600 ≤ L by omega)
  simp only [args, List.cons_append, List.nil_append]
  unfold t_139d_c22
  try fpay 51
  cwalk 12
  try onorm
  refine Reaches.third_eq (y := Nat.toB256 s.data.length)
    (by apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega) ?_
  refine Reaches.callRet (j := 132) (g := t_476b_c132) rfl
    (copy (n := s.data.length) (L := L - 1600) fork fits (by have := shape.head; omega) dsz (by omega) wf fp al
      (by omega) (by omega) (by omega) (by omega) fin (by slen) (by omega)) RetP.ret fun D q run => ?_
  obtain ⟨b1, x1, m1, g1, e1, hx1, -, fp1, af1, hg1⟩ := q
  cases e1
  subst hx1
  obtain ⟨m1', g1', eq1, -, key⟩ := Edit.copy (n := 20000) fp run
  clear run
  obtain ⟨kat, -, keep1⟩ := key ⟨wf, fp, by omega, by omega⟩
  have hm1 := St.memory_inj eq1
  have hg1' := St.gas_inj eq1
  rw [St.restack eq1]
  subst hm1 hg1'
  clear eq1
  have at1' := at1.keep lo (keeps_mono keep1 hfe)
  have wf1 := af1.wf
  have al1 := af1.al
  have hM1 := af1.cap
  have gr1 := af1.grow
  have hcm1 := calc_mono hM1
  have fin1 : f2 + 192 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_13b0_c22
  fpay 28
  fwalk 4
  refine Reaches.callRet (j := 95) (g := t_0ef4_c95) rfl
    (history_fwd (row := cdw s 4) (L := L - 1600) fork (cdw_lt _ _) gh nzh (by omega) wf1 fp1 al1 (by omega)
      hM1 (by omega) (by omega) fin1 (by slen) (by omega)) RetH.ret fun D q run => ?_
  obtain ⟨b2, m2, g2, e2, -, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', g2', fe2, sa2, -, eq2, room2, flo2, fhi2, keep2⟩ :=
    Edit.historyRun (n := 0) fork (cdw_lt _ _) ⟨wf1, fp1, by omega, by omega⟩ run
  clear run
  have hm2 := St.memory_inj eq2
  have sb2 : b2.state = b.state := (St.state_inj eq2).trans sa2
  rw [← hm2] at room2 keep2
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  clear eq2
  have fp3 : mword m2 64 = Nat.toB256 fe2 := room2.free
  have wf2 := af2.wf
  have al2 := af2.al
  have hM2 := af2.cap
  have gr2 := af2.grow
  have hcm2 := calc_mono hM2
  have fin3 : fe2 ≤ m2.size := by
    have h := af2.fin
    rw [fp3, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have at2 := at1'.keep lo (keeps_mono keep2 (by omega))
  have kat2 := kat.transport keep2 (by omega) (Nat.le_refl _)
  try unfold t_13b9_c22
  fpay 55
  fwalk 4
  have al := al2
  rd (x + 32)
  rw [at2.stamp]
  fwalk 1
  rd (x)
  rw [at2.ptr]
  rd (y)
  rw [at2.id]
  fwalk 5
  onorm
  refine Reaches.callRet (j := 135) (g := t_1a62_c135) rfl
    (fact_fwd (pf := Nat.toB256 r.id) (rl := Nat.toB256 1) (L := L - 1600) fork (by decide)
      (by rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt hid]; exact nzg) (by omega) wf2 fp3 al2 (by omega) hM2
      (by omega) (by omega) (by omega) (by slen) (by omega)) RetV.ret fun D q run => ?_
  obtain ⟨b4, x4, m4, g4, e4, hx4, fp4, af4, keep4, hg4⟩ := q
  cases e4
  subst hx4
  have hfh : Edit.factHash (Nat.toB256 1).toNat (Nat.toB256 r.id).toNat = Edit.factHash 1 r.id := by
    rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt hid, Nat.mod_eq_of_lt (show 1 < 2^256 by decide)]
  rw [hfh]
  obtain ⟨m4', g4', -, -, eq4⟩ := factRun (n := 0) ⟨wf2, fp3, by omega, by omega⟩ run
  clear run
  have sb4 : b4.state = b.state := (St.state_inj eq4).trans sb2
  clear eq4
  have kat4 := kat2.transport keep4 (by omega) (by omega)
  have wf4 := af4.wf
  have al4 := af4.al
  have hM4 := af4.cap
  have gr4 := af4.grow
  have hcm4 := calc_mono hM4
  have fin4 : fe2 + 128 ≤ m4.size := by
    have h := af4.fin
    rw [fp4, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  try unfold t_13cd_c22
  fpay 25
  fwalk 3
  refine Reaches.callRet (j := 136) (g := t_284b_c136) rfl
    (install_fwd (ptr := f2) (target := cdw s 36) (fields := keyWord s 68) fork hstatic (gh.state sb4) ht
      (by omega) (by omega) kat4.generic fits.generic
      (by rw [Edit.headOf_state sb4]; exact inc)
      (by rw [sto_state sb4]; exact apart) (by omega)
      (by rw [Edit.headOf_state sb4, installStamp_state sb4]; exact nzs)
      (by rw [Edit.headOf_state sb4, installStamp_state sb4]; exact nzd)
      hLb wf4 fp4 al4 hL (by omega) (by omega) (by omega) fin4
      (by slen) (by omega)) Ret0.ret fun D q run => ?_
  obtain ⟨b5, m5, g5, e5, af5, hg5⟩ := q
  cases e5
  obtain ⟨u, m5', g5', fe5, eq5, inst, -, -, -, -⟩ :=
    Edit.installRun (n := 0) fork ⟨wf4, fp4, by omega, by unfold Edit.installSpace Edit.advanceSpace; omega⟩
      ht (by omega) (by omega) kat4.generic fits.generic (fun j => cdw_lt _ _) run
  clear run
  have hm5 := St.memory_inj eq5
  have hg5' := St.gas_inj eq5
  rw [St.restack eq5]
  subst hm5 hg5'
  clear eq5
  have cm5 := calc_mono af5.cap
  try unfold t_13d3_c22
  fpay 31
  fwalk 2
  refine k b4 u _ _ sb4 ?_ (af5.trans (by omega) (Nat.le_refl _)) (by omega)
  rw [Edit.historyOf_state sb4]
  exact inst

end Blanc.Lift.FlatSafeOwner.Live.Update
