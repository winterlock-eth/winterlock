import FlatV.UpdateEnroll
import FlatV.UpdateRemove
import FlatV.UpdateEnd

/-! The inputs of a successful `edit` and the body after the grant's verifier
(entry 87 from block 10f1): the branch on `next.profile`, either arm, and
`_manager(survivor)` on the state the writes produce. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open Flat.Storage (builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The deleting branch's inputs: an occupied target, the all-zero key, no
possession proof, room for the group's write count. -/
structure Removal (s : Sevm) (b : Devm) : Prop where
  occupied : (Edit.lookup s b 36).stamp ≠ 0
  blank : Edit.editKeyBytes s = List.replicate 192 0
  noProof : Edit.sliceLen s 292 = 0
  inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64

/-- The installing branch's inputs: the checks of `_valid` (for a built-in
profile, its pinned dependency has code), the possession proof of a reusable key (an empty slice
for a one-time tree), the nonzero hashes `Registration` requires, room for the
group's write count, and the target group's head apart from the plan words. -/
structure Enrollment (s : Sevm) (b : Devm) : Prop where
  valid : ValidEnrollment s b 68
  pinnedNext : builtinCode (cdw s 68) ≠ 0 →
    (b.getCode (Nat.toB256 (profileWord (sto b s.currentTarget) (cdw s 68)).dependency).toAdr).toList ≠ []
  proof : if keyWord s 68 128 = 0 then Possession s b else Edit.sliceLen s 292 = 0
  history : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0
  grantFact : Edit.factHash 1 (Edit.lookup s b 4).id ≠ 0
  inc : (Edit.headOf s b (cdw s 36)).writes + 1 < 2^64
  apart : ∀ i, i < 2 → Apart (Edit.installHead (cdw s 36) (sto b s.currentTarget)) i
  stamp : Edit.installStamp s b (cdw s 36) (keyWord s 68) (Edit.headOf s b (cdw s 36))
    (Edit.lookup s b 4).stamp (Edit.factHash 1 (Edit.lookup s b 4).id) (Edit.acceptance s) ≠ 0
  date : Edit.dateHash (Edit.historyOf s b (cdw s 4)) (Edit.installStamp s b (cdw s 36) (keyWord s 68)
    (Edit.headOf s b (cdw s 36)) (Edit.lookup s b 4).stamp (Edit.factHash 1 (Edit.lookup s b 4).id)
    (Edit.acceptance s)) s.benvStat.time.toNat ≠ 0

/-- The survivor names a manager in every state the edit's writes can produce
from a state `o` with the entry's storage and code: the precondition of the
final `_manager(survivor)` check, stated on the written storage. -/
def SurvivorAfter (s : Sevm) (b : Devm) : Prop :=
  ∀ o d, Edit.Alike o b →
    (if cdw s 68 = 0 then
      (∃ c v w, Edit.Advanced s o (sto c s.currentTarget) ∧
        Edit.RowWords s c v (cdw s 36) (fun _ => 0) 0 0 0 ∧ Edit.DateClear s v w (cdw s 36) ∧
        Edit.RootMark s w d (cdw s 36)) ∧ (∀ z, d.getCode z = o.getCode z)
    else Edit.Installed s o d (cdw s 36) (keyWord s 68) (Edit.historyOf s o (cdw s 4))
      (Edit.lookup s b 4).stamp (Edit.factHash 1 (Edit.lookup s b 4).id) (Edit.acceptance s)) →
    Edit.Survivor s d

/-- The inputs of a successful edit. The signer's signature method supplies the walk of
`_verify` on the grant (`grant`, for example `GrantLsf.walk` for the built-in leanSPHINCS-f
or `VerifyWalk.original` for the built-in original leanSPHINCS). The signed deadline is an
input condition: the block time is not after it. -/
structure Prepared (s : Sevm) (b : Devm) : Prop where
  write : s.isStatic = false
  shape : EditShape s
  now : s.benvStat.time.toNat ≤ cdw s (Edit.grantPos s)
  genesis : GenesisHashes s b
  self : (selfCode s b).toList ≠ []
  allow : Edit.Allowed s b
  fields : Edit.Fits s 68
  grant : VerifyWalk s b (Edit.lookup s b 4).id (Edit.lookup s b 4).material (Edit.lookup s b 4).height
    (Edit.editHash s b 0 (Edit.grantDeadline s)) 0 (Edit.grantPtr s) (Edit.grantLen s)
  change : if cdw s 68 = 0 then Removal s b else Enrollment s b
  survivor : SurvivorAfter s b

/-- A grant by a signer whose key is the built-in leanSPHINCS-f at height 0: a
4,660-byte proof the pinned verifier accepts on the role-0 digest. -/
structure GrantLsf (s : Sevm) (b : Devm) : Prop where
  gate : Gate s b (Edit.lookup s b 4).id
  builtin : builtinCode (Edit.lookup s b 4).id = 1
  height : (Edit.lookup s b 4).height = 0
  length : cdw s (Edit.grantAt s) = 4660
  pinned : extHash b (Nat.toB256 (builtinProfile 1).dependency).toAdr =
    Nat.toB256 (builtinProfile 1).dependencyRuntime
  pinnedCode : (b.getCode (Nat.toB256 (builtinProfile 1).dependency).toAdr).toList ≠ []
  grant : Accepts s b (Nat.toB256 (builtinProfile 1).dependency).toAdr
    ((Nat.toB256 (Edit.lookup s b 4).material).toBytes ++
      ((Nat.toB256 (Edit.editHash s b 0 (Edit.grantDeadline s))).toBytes ++
        s.data.sliceD (Edit.grantPtr s).toNat 4660 0))

/-- Built-in code 1 supplies the grant's walk. -/
theorem GrantLsf.walk (fork : CoveredFork s.benvStat.fork) (shape : EditShape s) (g : GrantLsf s b) :
    VerifyWalk s b (Edit.lookup s b 4).id (Edit.lookup s b 4).material (Edit.lookup s b 4).height
      (Edit.editHash s b 0 (Edit.grantDeadline s)) 0 (Edit.grantPtr s) (Edit.grantLen s) := by
  have dsz := shape.size
  have hgr := shape.grant
  have dpo := shape.proofOffset
  have gp32 : (Edit.grantPos s + 32) % 2^256 = Edit.grantPos s + 32 := Nat.mod_eq_of_lt (by omega)
  have hlen : Edit.grantLen s = Nat.toB256 4660 := by
    unfold Edit.grantLen
    rw [Nat.mod_eq_of_lt (by unfold Edit.grantAt; rw [gp32]; omega), g.length]
  rw [hlen, g.height]
  exact VerifyWalk.lsf fork g.gate g.builtin (rowView_id_lt s b _) g.pinned g.pinnedCode g.grant

theorem emptyFlag_ne (h : (Edit.lookup s b 36).stamp = 0) : emptyFlag s b ≠ 0 := by
  unfold emptyFlag
  rw [h]
  show B256.eqCheck _ _ ≠ 0
  unfold B256.eqCheck
  rw [ite_eq_left (show Nat.toB256 0 = 0 from rfl)]
  decide

theorem emptyFlag_zero (h : (Edit.lookup s b 36).stamp ≠ 0) : emptyFlag s b = 0 := by
  unfold emptyFlag
  show B256.eqCheck _ _ = 0
  unfold B256.eqCheck
  rw [ite_eq_right]
  intro e
  have lt := (Edit.rowView_fields s b (cdw s 36)).2.2.2
  have := congrArg B256.toNat e
  rw [toNat_toB256', Nat.mod_eq_of_lt (by unfold Edit.lookup at h ⊢; exact lt)] at this
  exact h this

set_option maxRecDepth 8192 in
/-- From the branch on `next.profile` (block 10f1) to the body's return, in a
state `a` after the grant's verifier (entry storage, nonempty code kept). -/
theorem action {a : Devm} {f fe f2 L x y : Nat} (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b)
    (al : Edit.Alike a b)
    (at1 : RowAt M f fe x y (Edit.lookup s b 4)) (lo : 128 ≤ f) (hfe : fe ≤ f2)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f2) (al' : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 44224 ≤ L) (hf : f2 + 71840 ≤ L) (fin : f2 ≤ M.size)
    (sz : 96 ≤ M.size) (room : S.length ≤ 1)
    (gas : 3830000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St a (emptyFlag s b :: Nat.toB256 x :: (args s ++ tag :: S)) M G) t_10f1_c87
      (Ret0 L 3830000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have cL := calc_mono (show L - 4224 ≤ L by omega)
  have own := ok.self
  have sh := ok.shape
  have gha : GenesisHashes s a := genesisHashes_alike ok.genesis al own
  have xl := at1.lo
  have xh := at1.hi
  have flds := Edit.rowView_fields s b (cdw s 4)
  have branch := ok.change
  have surv := ok.survivor
  simp only [args, List.cons_append, List.nil_append]
  unfold t_10f1_c87
  fpay 35
  fwalk 6
  rw [dataWord_eq, Nat.mod_eq_of_lt (by decide : 68 < 2^256)]
  refine Reaches.branch_cases (fun h => ?_) (fun h => ?_)
  · -- `next.profile == 0`: delete
    have zero : cdw s 68 = 0 := by
      try onorm at h
      have := cdw_lt s 68
      simp only [Nat.reducePow] at this h ⊢
      omega
    rw [ite_eq_left zero] at branch
    unfold SurvivorAfter at surv
    refine remove (L := L - 4224) fork ok.write sh ok.fields gha (emptyFlag_zero branch.occupied)
      branch.blank branch.noProof (by rw [al.headOf_eq own]; exact branch.inc) (by omega) wf fp al' (by omega)
      (by omega) (by omega) (by omega) fin (by omega) (by omega) ?_
    intro e m g eff logs code af hg
    obtain ⟨c, v, w, adv, -, rows, date, root⟩ := eff
    have ale : Edit.Alike a b := al
    have mgr : Edit.Survivor s e :=
      surv a e ale (by rw [ite_eq_left zero]; exact ⟨⟨c, v, w, adv, rows, date, root⟩, code⟩)
    have ghe : GenesisHashes s e := by
      refine ⟨gha.fact, ?_⟩
      have mt : genesisMaterial s e = genesisMaterial s a := by
        unfold genesisMaterial selfCode
        rw [code]
      rw [mt]
      exact gha.stamp
    have cm := calc_mono af.cap
    obtain ⟨f5, fp5, lo5, fin5, cap5, gr5, wf5, al5⟩ := af.free
    refine Reaches.mono (finish (L := L) fork sh ghe mgr hLb wf5 fp5 al5 hL (by omega) (by omega) lo5 (by omega)
      (by omega) (by omega)) ?_
    rintro o ⟨b', m', g', rfl, af', hg'⟩
    exact ⟨b', m', g', rfl, af'.trans (by omega) (Nat.le_refl _), by omega⟩
  · -- `next.profile != 0`: install
    have nz : cdw s 68 ≠ 0 := by
      intro z
      apply h
      rw [z]
      rfl
    rw [ite_eq_right nz] at branch
    unfold SurvivorAfter at surv
    have va : ValidEnrollment s a 68 := validEnrollment_alike branch.valid al branch.pinnedNext
    have proofa : if keyWord s 68 128 = 0 then Possession s a else Edit.sliceLen s 292 = 0 := by
      have p := branch.proof
      split
      · next z =>
        rw [ite_eq_left z] at p
        exact ⟨by rw [al.editHash_eq own]; exact p.walk.mono ⟨fun x => congrFun al.stor x, al.code⟩, p.fact⟩
      · next z =>
        rw [ite_eq_right z] at p
        exact p
    have owna : (selfCode s a).toList ≠ [] := by
      rw [show selfCode s a = selfCode s b from al.code _ own]
      exact own
    refine enroll (L := L - 4224) (r := Edit.lookup s b 4) fork ok.write sh gha owna ok.fields va proofa
      (by rw [al.material own, al.sto]; exact branch.history) branch.grantFact (rowView_id_lt s b _) flds.2.2.2
      (by rw [al.headOf_eq own]; exact branch.inc) (by rw [al.sto]; exact branch.apart)
      (by rw [al.headOf_eq own, installStamp_alike al own]; exact branch.stamp)
      (by rw [al.headOf_eq own, installStamp_alike al own, historyOf_alike al own]; exact branch.date)
      at1 lo hfe (by omega) wf fp al' (by omega) (by omega) (by omega) fin room (by omega) ?_
    intro o u m g sto' code' inst af hg
    have alo : Edit.Alike o b := al.trans ⟨sto', code'⟩
    have mgr : Edit.Survivor s u := surv o u alo (by rw [ite_eq_right nz]; exact inst)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ucode, -⟩ := inst
    have ghu : GenesisHashes s u := by
      refine ⟨gha.fact, ?_⟩
      have mt : genesisMaterial s u = genesisMaterial s a := by
        have e : selfCode s u = selfCode s a := by
          unfold selfCode
          rw [ucode, code' _ owna]
        unfold genesisMaterial
        rw [e]
      rw [mt]
      exact gha.stamp
    have cm := calc_mono af.cap
    obtain ⟨f5, fp5, lo5, fin5, cap5, gr5, wf5, al5⟩ := af.free
    refine Reaches.mono (finish (L := L) fork sh ghu mgr hLb wf5 fp5 al5 hL (by omega) (by omega) lo5 (by omega)
      (by omega) (by omega)) ?_
    rintro o' ⟨b', m', g', rfl, af', hg'⟩
    exact ⟨b', m', g', rfl, af'.trans (by omega) (Nat.le_refl _), by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
