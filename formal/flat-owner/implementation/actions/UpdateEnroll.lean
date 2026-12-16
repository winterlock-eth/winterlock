import FlatV.UpdatePlace
import FlatV.UpdateValid
import FlatV.UpdateOpeningAllowed
import FlatV.EditPossession
import FlatV.LiveSurvival
import FlatV.EditStamp

/-! The installing branch of `edit` (`next.profile != 0`, entry 87 from
block 1300) up to join 23: `_valid(next)` (171), `next.height` (145), then
for a reusable key (height 0) the possession proof (`UpdatePossession`) and
for a one-time tree an empty possession slice, and join 22 (`UpdatePlace`).
A reusable key is covered for the built-in leanSPHINCS-f (its possession
proof goes to the pinned verifier); a one-time tree for any profile `_valid`
accepts. A reusable key with another profile (possession through a
configured adapter) is an open item. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Flat.Storage (builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}


/-! ### Carrying input conditions over a verifier call

A verifier call keeps the storage and the code of every account that has
code (`Edit.Alike`); with the owner's code nonempty these conditions read the
same afterwards. -/

theorem alike_of {a c : Devm} (st : a.getStor = c.getStor)
    (code : ∀ z, (c.getCode z).toList ≠ [] → a.getCode z = c.getCode z) (sb : c.state = b.state) :
    Edit.Alike a b := by
  refine ⟨st.trans (stor_eq_of_state sb), fun z hz => ?_⟩
  rw [code z (by rw [code_eq_of_state sb]; exact hz), code_eq_of_state sb]

theorem genesisHashes_alike {a : Devm} (gh : GenesisHashes s b) (al : Edit.Alike a b)
    (own : (selfCode s b).toList ≠ []) : GenesisHashes s a :=
  ⟨gh.fact, by rw [al.material own]; exact gh.stamp⟩

theorem planWord_alike {a : Devm} (al : Edit.Alike a b) (own : (selfCode s b).toList ≠ []) :
    planWord s a = planWord s b := by
  unfold planWord
  rw [al.sto, al.material own]

theorem installStamp_alike {a : Devm} (al : Edit.Alike a b) (own : (selfCode s b).toList ≠ []) (target : Nat)
    (fields : Nat → Nat) (hw : HeadWords) (prior authority acceptance : Nat) :
    Edit.installStamp s a target fields hw prior authority acceptance =
      Edit.installStamp s b target fields hw prior authority acceptance := by
  unfold Edit.installStamp Edit.installContext
  rw [planWord_alike al own]

theorem historyOf_alike {a : Devm} (al : Edit.Alike a b) (own : (selfCode s b).toList ≠ []) (row : Nat) :
    Edit.historyOf s a row = Edit.historyOf s b row := by
  unfold Edit.historyOf
  simp only [al.sto, al.material own]

theorem gate_alike {a : Devm} {id : Nat} (g : Gate s b id) (al : Edit.Alike a b) : Gate s a id :=
  ⟨by rw [al.sto]; exact g.admitted, by rw [al.sto]; exact g.unretired⟩

/-- Plain code is nonempty. -/
theorem plain_ne {d : Devm} {addr : Adr} (p : Plain d addr) : (d.getCode addr).toList ≠ [] := by
  intro z
  apply p.1
  rw [ByteArray.size_eq_length_toList, z]
  rfl

theorem plain_alike {a d : Devm} {addr : Adr} (p : Plain d addr) (al : Edit.Alike a d) : Plain a addr := by
  have e := al.code addr (plain_ne p)
  unfold Plain at p ⊢
  rw [e]
  exact p

/-- `Profiles.present(p)` of a configured profile reads only nonempty code. -/
theorem present_alike {a d : Devm} {q : Flat.Storage.Profile} (p : ProfilePresent d q) (al : Edit.Alike a d) :
    ProfilePresent a q := by
  obtain ⟨pa, ha, dep⟩ := p
  refine ⟨plain_alike pa al, (extHash_kept (plain_ne pa) (al.code _ (plain_ne pa))).trans ha, ?_⟩
  rcases dep with z | ⟨nz, pd, hd⟩
  · exact .inl z
  · exact .inr ⟨nz, plain_alike pd al, (extHash_kept (plain_ne pd) (al.code _ (plain_ne pd))).trans hd⟩

/-- `ValidEnrollment` in a state with the same storage and nonempty code: a
configured profile's presence reads only plain code; a built-in profile's
pinned dependency must have code. -/
theorem validEnrollment_alike {a : Devm} {off : Nat} (v : ValidEnrollment s b off) (al : Edit.Alike a b)
    (ne : builtinCode (keyWord s off 0) ≠ 0 →
      (b.getCode (Nat.toB256 (profileWord (sto b s.currentTarget) (keyWord s off 0)).dependency).toAdr).toList
        ≠ []) :
    ValidEnrollment s a off := by
  obtain ⟨⟨gate, ob⟩, mat, nz, rt, kind⟩ := v
  have e : sto a s.currentTarget = sto b s.currentTarget := al.sto
  refine ⟨⟨gate_alike gate al, ?_⟩, mat, nz, rt, ?_⟩
  · unfold Observed PresentFor at ob ⊢
    rw [e]
    rcases ob with ⟨c, h⟩ | ⟨c, p⟩
    · exact .inl ⟨c, (extHash_kept (ne c) (al.code _ (ne c))).trans h⟩
    · exact .inr ⟨c, present_alike p al⟩
  · unfold EnrollmentKind oneTimeByte at kind ⊢
    rw [e]
    exact kind

/-- What a reusable key's possession proof needs: `_verify` for `next`'s key (at
height 0) on the role-1 digest and the possession slice returns (`VerifyWalk`, which
each signature method supplies), and the possession fact is nonzero. -/
structure Possession (s : Sevm) (b : Devm) : Prop where
  walk : VerifyWalk s b (cdw s 68) (keyWord s 68 32) 0 (Edit.editHash s b 1 (Edit.grantDeadline s)) 0
    (Edit.slicePtr s 292) (Edit.sliceLen s 292)
  fact : Edit.factHash 2 (cdw s 68) ≠ 0

/-- A possession proof for a `next` key that is the built-in leanSPHINCS-f
(code 1): a 4,660-byte proof the pinned verifier accepts on the role-1 digest. -/
structure PossessionLsf (s : Sevm) (b : Devm) : Prop where
  gate : Gate s b (cdw s 68)
  code1 : builtinCode (cdw s 68) = 1
  length : cdw s (Edit.sliceWord s 292) = 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  pinnedCode : (b.getCode (Nat.toB256 (builtinProfile 1).dependency).toAdr).toList ≠ []
  approval : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (keyWord s 68 32)).toBytes ++
      ((Nat.toB256 (Edit.editHash s b 1 (Edit.grantDeadline s))).toBytes ++
        s.data.sliceD (Edit.slicePtr s 292).toNat 4660 0))
  fact : Edit.factHash 2 (cdw s 68) ≠ 0

/-- Built-in code 1 supplies the possession walk. -/
theorem PossessionLsf.possession (fork : CoveredFork s.benvStat.fork) (shape : EditShape s)
    (p : PossessionLsf s b) : Possession s b := by
  have pe := shape.possession
  have dsz := shape.size
  have hlen : Edit.sliceLen s 292 = Nat.toB256 4660 := by
    unfold Edit.sliceLen
    rw [Nat.mod_eq_of_lt (by unfold Edit.sliceWord at pe ⊢; omega), p.length]
  refine ⟨?_, p.fact⟩
  rw [hlen]
  exact VerifyWalk.lsf fork p.gate p.code1 (cdw_lt _ _) p.pinned p.pinnedCode p.approval

set_option maxRecDepth 8192 in
/-- The installing branch from block 1300 for the issuer row `r` in memory at
`x`: the continuation gets `_install`'s effect from the state `o` it starts
in, with the acceptance `Edit.acceptance s`. -/
theorem enroll {f fe f2 L x y : Nat} {r : RowData} {E : B256} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false) (shape : EditShape s)
    (gh : GenesisHashes s b) (own : (selfCode s b).toList ≠ []) (fits : Edit.Fits s 68)
    (valid : ValidEnrollment s b 68)
    (proof : if keyWord s 68 128 = 0 then Possession s b else Edit.sliceLen s 292 = 0)
    (nzh : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0)
    (nzg : Edit.factHash 1 r.id ≠ 0) (hid : r.id < 2^256) (hst : r.stamp < 2^256)
    (inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64)
    (apart : ∀ i, i < 2 → Apart (Edit.installHead (cdw s 36) (sto b s.currentTarget)) i)
    (nzs : Edit.installStamp s b (cdw s 36) (keyWord s 68) (Edit.headOf s b (cdw s 36)) r.stamp
      (Edit.factHash 1 r.id) (Edit.acceptance s) ≠ 0)
    (nzd : Edit.dateHash (Edit.historyOf s b (cdw s 4)) (Edit.installStamp s b (cdw s 36) (keyWord s 68)
      (Edit.headOf s b (cdw s 36)) r.stamp (Edit.factHash 1 r.id) (Edit.acceptance s)) s.benvStat.time.toNat ≠ 0)
    (at1 : RowAt M f fe x y r) (lo : 128 ≤ f) (hfe : fe ≤ f2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f2) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 40000 ≤ L) (hf : f2 + 67616 ≤ L) (fin : f2 ≤ M.size)
    (room : S.length ≤ 1)
    (gas : 3750000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ o u m g, o.getStor = b.getStor → (∀ z, (b.getCode z).toList ≠ [] → o.getCode z = b.getCode z) →
      Edit.Installed s o u (cdw s 36) (keyWord s 68) (Edit.historyOf s o (cdw s 4)) r.stamp
        (Edit.factHash 1 r.id) (Edit.acceptance s) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 3750000 →
      Reaches prog s (St u (E :: Nat.toB256 x :: (args s ++ tag :: S)) m g) t_13d5_c23 P) :
    Reaches prog s (St b (E :: Nat.toB256 x :: (args s ++ tag :: S)) M G) t_1300_c87 P := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have cL1 := calc_mono (show L - 32000 ≤ L by omega)
  have cL2 := calc_mono (show L - 12000 ≤ L by omega)
  have xl := at1.lo
  have xh := at1.hi
  have yl := at1.qlo
  have yh := at1.qhi
  have fd : cdw s 196 < 2^8 := fits.depth
  have kw : keyWord s 68 128 = cdw s 196 := rfl
  simp only [args, List.cons_append, List.nil_append]
  unfold t_1300_c87
  fpay 28
  fwalk 4
  refine Reaches.callRet (j := 171) (g := t_2644_c171) rfl
    (valid_fwd (L := L - 32000) fork valid (by omega) wf fp al (by omega) (by omega) (by omega) (by omega) fin
      (by slen) (by omega)) RetS0.ret fun D q run => ?_
  obtain ⟨b1, m1, g1, e1, sb1, af1, hg1⟩ := q
  cases e1
  obtain ⟨-, ⟨fe1, room1, flo1, fhi1, keep1⟩, -, -⟩ :=
    enrollment_valid_frame (n := 0) ⟨wf, fp, by omega, by omega⟩ fork run
  clear run
  have fp1 : mword m1 64 = Nat.toB256 fe1 := room1.free
  have wf1 := af1.wf
  have al1 := af1.al
  have hM1 := af1.cap
  have gr1 := af1.grow
  have hcm1 := calc_mono hM1
  have fin1 : fe1 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have at1' := at1.keep lo (keeps_mono keep1 hfe)
  have hfe1 : fe ≤ fe1 := by omega
  try unfold t_1309_c87
  fpay 45
  fwalk 10
  refine Reaches.callRet (j := 145) (g := t_47d2_c145) rfl
    (field8_fwd (off := 196) (by onorm) (by decide) fd fork (by slen) (by omega)) Leaf1.ret
    fun D q run => ?_
  obtain ⟨_, _, g2, e2, hg2⟩ := q
  cases e2
  obtain ⟨g2', e2⟩ := field8_run (off := 196) (by decide) run
  have hg2' := St.gas_inj e2
  rw [e2]
  clear e2 run
  try unfold t_131a_c87
  fpay 35
  fwalk 6
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- `next.height == 0`: a reusable key and its possession proof
    have z : keyWord s 68 128 = 0 := by
      rw [kw]
      (try onorm at h)
      (try simp only [mask8] at h)
      omega
    rw [ite_eq_left z] at proof
    have hacc : Edit.acceptance s = Edit.factHash 2 (cdw s 68) := by
      unfold Edit.acceptance
      rw [ite_eq_left z]
      rfl
    rw [hacc] at nzs nzd k
    refine possession (L := L - 12000) fork shape (gh.state sb1) fits z
      (by rw [Edit.editHash_state sb1]; exact proof.walk.mono (Preserves.of_state sb1)) proof.fact at1' lo hfe1
      (by omega) wf1 fp1
      al1 (by omega) (by omega) (by omega) fin1 room (by omega) ?_
    intro a m g f4 st4 code4 at4 hf4 fp4 fin4 af4 hg4
    have al4 : Edit.Alike a b := alike_of st4 code4 sb1
    have gr4 := af4.grow
    have cm4 := calc_mono af4.cap
    refine place (acc := Edit.factHash 2 (cdw s 68)) (L := L) fork hstatic shape
      (genesisHashes_alike gh al4 own) fits
      (by rw [al4.material own, al4.sto]; exact nzh) nzg hid hst
      (by rw [al4.headOf_eq own]; exact inc) (by rw [al4.sto]; exact apart)
      (by rw [al4.headOf_eq own, installStamp_alike al4 own]; exact nzs)
      (by rw [al4.headOf_eq own, installStamp_alike al4 own, historyOf_alike al4 own]; exact nzd)
      at4 lo hf4 hLb af4.wf fp4 af4.al hL (by have := af4.cap; omega) (by have := af4.cap; omega) fin4 (by omega)
      (by omega) ?_
    intro o u m5 g5 so inst af5 hg5
    have alo : Edit.Alike o b := al4.trans (Edit.Alike.of_state so)
    exact k o u m5 g5 alo.stor alo.code inst (af5.trans (by omega) (Nat.le_refl _)) (by omega)
  · -- `next.height != 0`: a one-time tree, no possession proof
    have nz : keyWord s 68 128 ≠ 0 := by
      rw [kw]
      intro c
      apply h
      rw [c]
      rfl
    rw [ite_eq_right nz] at proof
    have hacc : Edit.acceptance s = 0 := by
      unfold Edit.acceptance
      rw [ite_eq_right nz]
    rw [hacc] at nzs nzd k
    try unfold t_1365_c87
    fpay 30
    fwalk 4
    refine Reaches.branchTo_cases (g := t_139d_c22) rfl (fun h => ?_) (fun _ => ?_)
    · exfalso
      rw [proof] at h
      revert h
      onorm
      decide
    refine Reaches.top_eq (y := Nat.toB256 0) rfl ?_
    refine place (acc := 0) (L := L) fork hstatic shape (gh.state sb1) fits
      (by rw [genesisMaterial_state sb1, sto_state sb1]; exact nzh) nzg hid hst
      (by rw [Edit.headOf_state sb1]; exact inc) (by rw [sto_state sb1]; exact apart)
      (by rw [Edit.headOf_state sb1, installStamp_state sb1]; exact nzs)
      (by rw [Edit.headOf_state sb1, installStamp_state sb1, Edit.historyOf_state sb1]; exact nzd)
      at1' lo hfe1 hLb wf1 fp1 al1 hL (by omega) (by omega) fin1 (by omega) (by omega) ?_
    intro o u m5 g5 so inst af5 hg5
    have alo : Edit.Alike o b := Edit.Alike.of_state (so.trans sb1)
    exact k o u m5 g5 alo.stor alo.code inst (af5.trans (by omega) (Nat.le_refl _)) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Update
