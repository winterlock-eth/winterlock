import FlatV.MigrationConfig

/-! The self-edit that replaces a manager row's key (rotation). Its survivor is the
rotated row itself, so the survivor condition `SurvivorAfter` is shown from `_install`'s
effect (`Edit.installedLook`). -/

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm}

/-- The common shape of both branches after `_advance` (a copy of edit's private `effect`). -/
theorem migrationEffect {o c v d : Devm} (al : Alike o b) (sep : Separated s b)
    (hu : Advanced s o (sto c s.currentTarget))
    (rows : ∀ j, (∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256) →
      sto v s.currentTarget j = sto c s.currentTarget j)
    (late : ∀ j, (cdw s 36 = 0 → j % 2^256 ≠ 0) → j % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 →
      sto d s.currentTarget j = sto v s.currentTarget j)
    (zero : sto d s.currentTarget 0 = markedSlot0 s (sto v s.currentTarget)) :
    HeadEffect s b d := by
  have so : sto o s.currentTarget = sto b s.currentTarget := al.sto
  have hk : installHead (cdw s 36) (sto o s.currentTarget) = headWord s b := by
    unfold headWord
    rw [so]
  have low := sep.low
  have head := sep.head
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rowWrites] at low head
  obtain ⟨⟨k0,k1⟩,⟨l0,l1⟩,⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩,⟨d0,d1⟩,⟨e0,e1⟩,⟨f0,f1⟩⟩ := low
  have row : ∀ i < 2, ∀ j < 5, (headWord s b + i) % 2^256 ≠ (mapSlot (cdw s 36) 3 + j) % 2^256 := by
    intro i hi j hj
    obtain ⟨g0,g1,g2,g3,g4,_⟩ := head i hi
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  have date : ∀ i < 2, (headWord s b + i) % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 := fun i hi => (head i hi).2.2.2.2.2
  -- words of `c` outside the head equal `b`'s
  have hc : ∀ j, j % 2^256 ≠ headWord s b % 2^256 → j % 2^256 ≠ (headWord s b + 1) % 2^256 →
      sto c s.currentTarget j = sto b s.currentTarget j := by
    intro j x y
    rw [← so]
    exact hu.other j (by rw [hk]; exact x) (by rw [hk]; exact y)
  -- a slot outside the row, the dated slot and slot 0 (for row 0) keeps `c`'s word
  have keep : ∀ j, (∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256) →
      (cdw s 36 = 0 → j % 2^256 ≠ 0) → j % 2^256 ≠ mapSlot (cdw s 36) 6 % 2^256 →
      sto d s.currentTarget j = sto c s.currentTarget j := fun j r z t => (late j z t).trans (rows j r)
  have zero_row : ∀ i, i < 5 → 0 % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using fun e => a0 e.symm
    · exact fun e => b0 e.symm
    · exact fun e => c0 e.symm
    · exact fun e => d0 e.symm
    · exact fun e => e0 e.symm
  have one_row : ∀ i, i < 5 → 1 % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using fun e => a1 e.symm
    · exact fun e => b1 e.symm
    · exact fun e => c1 e.symm
    · exact fun e => d1 e.symm
    · exact fun e => e1 e.symm
  refine ⟨?_, ?_, ⟨o, al, ?_, ?_, ?_⟩, ?_⟩
  · rw [zero]
    unfold markedSlot0
    rw [rows 0 zero_row, hc 0 (fun e => k0 e.symm) (fun e => l0 e.symm)]
  · rw [keep 1 one_row (fun _ => by decide) (fun e => f1 e.symm), hc 1 (fun e => k1 e.symm) (fun e => l1 e.symm)]
  · have r := keep (headWord s b) (row 0 (by decide)) (fun _ => k0) (by simpa using date 0 (by decide))
    rw [r, ← hk]
    exact hu.digest
  · have r := keep (headWord s b + 1) (row 1 (by decide)) (fun _ => l0) (date 1 (by decide))
    rw [r, ← hk]
    exact hu.epoch
  · have r := keep (headWord s b + 1) (row 1 (by decide)) (fun _ => l0) (date 1 (by decide))
    rw [r, ← hk]
    exact hu.count
  · intro j ⟨x, y, r, z⟩
    simp only [rowWrites, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at r
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := r
    have rj : ∀ i, i < 5 → j % 2^256 ≠ (mapSlot (cdw s 36) 3 + i) % 2^256 := by
      intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
      · simpa using r0
      · exact r1
      · exact r2
      · exact r3
      · exact r4
    rw [keep j rj z r5, hc j x y]

/-- An installation from a state `o` alike to `b` (for example within `SurvivorAfter`): the
head effect, the live target row and the code of every account that had code. The argument
of `Applied.live`, which needs the whole `Applied`. -/
theorem installedLook {o : Devm} (alo : Alike o b)
    (inst : Installed s o d (cdw s 36) (keyWord s 68) (historyOf s o (cdw s 4)) (lookup s b 4).stamp
      (factHash 1 (lookup s b 4).id) (acceptance s)) (sep : Separated s b) (ht : cdw s 36 < 2^128) :
    HeadEffect s b d ∧ (∃ c, lookup s d 36 = liveRow s b c o) ∧
      (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) := by
  obtain ⟨c, v, w, hu, _, _, rows, root, date, _, ucode, _⟩ := inst
  have eff : HeadEffect s b d := by
    refine migrationEffect alo sep hu rows.other (fun j z t => (date.other j t).trans (root.frame z)) ?_
    rw [date.other 0 (by have := (sep.low (mapSlot (cdw s 36) 6) (by simp [rowWrites])).1; exact fun e => this e.symm),
      root.slot0]
    rfl
  have so : sto o s.currentTarget = sto b s.currentTarget := alo.sto
  have hk : installHead (cdw s 36) (sto o s.currentTarget) = headWord s b := by
    unfold headWord
    rw [so]
  have low := sep.low
  have head := sep.head
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, rowWrites] at low head
  obtain ⟨⟨k0,_⟩,⟨l0,_⟩,⟨a0,_⟩,⟨b0,_⟩,⟨c0,_⟩,⟨d0,_⟩,⟨e0,_⟩,⟨f0,_⟩⟩ := low
  have tm : cdw s 36 % 2^128 = cdw s 36 := Nat.mod_eq_of_lt ht
  -- slot 0 at `c` is `b`'s
  have c0eq : sto c s.currentTarget 0 = sto b s.currentTarget 0 := by
    rw [← so]
    exact hu.other 0 (by rw [hk]; exact fun e => k0 e.symm) (by rw [hk]; exact fun e => l0 e.symm)
  have era_c : eraWord (sto c s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [c0eq]
  -- the row words at `d` are those `_store` wrote
  have dv : ∀ i, i < 5 → sto d s.currentTarget (mapSlot (cdw s 36) 3 + i) =
      sto v s.currentTarget (mapSlot (cdw s 36) 3 + i) := by
    intro i hi
    rw [date.other _ (sep.row i hi)]
    apply root.frame
    intro _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using a0
    · exact b0
    · exact c0
    · exact d0
    · exact e0
  have w0 := dv 0 (by decide)
  simp only [Nat.add_zero] at w0
  have rowEq : loadData (sto d s.currentTarget) (mapSlot (cdw s 36) 3) =
      loadData (sto v s.currentTarget) (mapSlot (cdw s 36) 3) := by
    simp only [loadData, w0, dv 1 (by decide), dv 2 (by decide), dv 3 (by decide), dv 4 (by decide)]
  -- `_rootWritten` is set for row 0, so the computed genesis row is off
  have d0eq : sto d s.currentTarget 0 = sto w s.currentTarget 0 := date.other 0 (fun e => f0 e.symm)
  have hg : ¬ genesisFlag (sto d s.currentTarget) (cdw s 36) (eraWord (sto d s.currentTarget)) := by
    rintro ⟨z, _, bit⟩
    have t0 : cdw s 36 = 0 := by rw [tm] at z; exact z
    have s0 := root.slot0
    rw [ite_eq_left t0] at s0
    rw [d0eq, s0] at bit
    have := sto_lt v s.currentTarget 0
    omega
  -- the epoch word of the group head at `d`
  have hw1 : sto d s.currentTarget (headWord s b + 1) = sto c s.currentTarget (headWord s b + 1) := by
    obtain ⟨g0,g1,g2,g3,g4,g5⟩ := head 1 (by decide)
    rw [date.other _ g5, root.frame (fun _ => l0)]
    apply rows.other
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · simpa using g0
    · exact g1
    · exact g2
    · exact g3
    · exact g4
  have ep := hu.epoch
  rw [hk, ← hw1] at ep
  have eb := (headOf_bounds s o (cdw s 36)).2.1
  have ed : eraWord (sto d s.currentTarget) = eraWord (sto b s.currentTarget) := eff.era_eq
  have hwdef : headWord s b = headSlot (eraWord (sto b s.currentTarget)) (cdw s 36 / 2^64 % 2^64) := rfl
  have look : lookup s d 36 = liveRow s b c o := by
    unfold lookup rowView rawRow
    dsimp only
    rw [ite_eq_right hg, tm, rowEq, rows.row, ite_eq_left]
    · unfold liveRow
      rw [era_c]
    · dsimp only
      refine ⟨?_, ?_⟩
      · rw [ed, era_c, Nat.mod_eq_of_lt (eraWord_lt _)]
      · unfold storedEpoch
        rw [ed, ← hwdef, ep, Nat.mod_eq_of_lt eb]
  exact ⟨eff, ⟨c, look⟩, fun x hx => (ucode x).trans (alo.code x hx)⟩

end Blanc.Lift.FlatSafeOwner.Edit

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p q : Profile}

/-- Inputs for the self-edit that replaces row `z`'s key `r` by a reusable key with
profile ID `id` (signer, target and survivor are `z`). The grant is signed with `r`'s
key (`grant`, the walk of `_verify` for its signature method), the possession proof
with the new key (`accept`). No manager status, profile admission or successful
execution is assumed for the edited book. -/
structure Rotation (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (id : Nat) : Prop where
  call : Entry s b Edit.selector 7500000
  signer : cdw s 4 = z
  target : cdw s 36 = z
  hint : cdw s 324 = z
  shape : Update.EditShape s
  now : s.benvStat.time.toNat ≤ cdw s (Edit.grantPos s)
  genesis : GenesisHashes s b
  own : (selfCode s b).toList ≠ []
  profileId : cdw s 68 = id
  material : keyWord s 68 32 ≠ 0
  global : keyWord s 68 64 = 0
  start : keyWord s 68 96 = 0
  height : keyWord s 68 128 = 0
  rights : keyWord s 68 160 = r.rights
  pinned : builtinCode id ≠ 0 →
    (b.getCode (Nat.toB256 (builtinProfile (builtinCode id)).dependency).toAdr).toList ≠ []
  grant : VerifyWalk s b r.id r.material r.height (Edit.editHash s b 0 (Edit.grantDeadline s)) 0
    (Edit.grantPtr s) (Edit.grantLen s)
  accept : VerifyWalk s b id (keyWord s 68 32) 0 (Edit.editHash s b 1 (Edit.grantDeadline s)) 0
    (Edit.slicePtr s 292) (Edit.sliceLen s 292)
  possession : Edit.factHash 2 id ≠ 0
  history : Edit.dateHash 0 (genesisStampOf s (genesisMaterial s b)) (createdWord (sto b s.currentTarget)) ≠ 0
  fact : Edit.factHash 1 r.id ≠ 0
  inc : (Edit.headOf s b z).writes + 1 < 2^64
  stamp : Edit.installStamp s b z (keyWord s 68) (Edit.headOf s b z) r.stamp (Edit.factHash 1 r.id)
    (Edit.acceptance s) ≠ 0
  date : Edit.dateHash (Edit.historyOf s b z) (Edit.installStamp s b z (keyWord s 68) (Edit.headOf s b z)
    r.stamp (Edit.factHash 1 r.id) (Edit.acceptance s)) s.benvStat.time.toNat ≠ 0
  layout : Edit.Separated s b
  status : Edit.Untouched s b (mapSlot id 5)
  profile : ∀ i, i < 6 → Edit.Untouched s b (mapSlot id 4 + i)
  oldMark : Edit.Untouched s b (mapSlot r.id 5)

structure CanRotate (r : RowData) : Prop where
  rotate : r.rights &&& 2 ≠ 0
  bound : r.rights ≤ 32
  global : r.scope = 0

/-- A key whose profile is not one-time has a zero `_oneTime` flag. -/
theorem Admitted.reusable (a : Admitted s b id p) (kind : p.oneTime = false) :
    oneTimeByte s b id = 0 := by
  by_contra h
  have e := (oneTimeByte_profile s b id).mp h
  rw [show profileWord (sto b s.currentTarget) id = p from a.descriptor, kind] at e
  exact Bool.false_ne_true e

/-- The rotation's inputs, a manager row that may rotate, and an admitted
reusable next key with its code present prepare a successful edit. -/
theorem Rotation.prepare (args : Rotation s b z r id) (manager : Holds s b z r p)
    (can : CanRotate r) (active : Admitted s b id q) (kind : q.oneTime = false)
    (next : PresentFor b id q) (nz : id ≠ 0) : Update.Prepared s b := by
  have prior : Edit.lookup s b 4 = r := by
    unfold Edit.lookup; rw [args.signer]; exact manager.live
  have set : cdw s 68 ≠ 0 := by rw [args.profileId]; exact nz
  have kid : keyWord s 68 0 = id := args.profileId
  have bit : r.rights % 2 = 1 := manager.manage
  have dep : builtinCode id ≠ 0 → (b.getCode (Nat.toB256 q.dependency).toAdr).toList ≠ [] := by
    intro bc
    have e : q = builtinProfile (builtinCode id) := by
      rw [← show profileWord (sto b s.currentTarget) id = q from active.descriptor]
      unfold profileWord
      rw [ite_eq_left bc]
    rw [e]
    exact args.pinned bc
  have self : cdw s 4 = cdw s 36 := args.signer.trans args.target.symm
  refine ⟨args.call.write, args.shape, args.now, args.genesis, args.own, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Edit.Allowed, ite_eq_left self, prior]
    exact ⟨can.rotate, args.rights, args.global.trans can.global.symm⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [args.global]; decide
    · rw [args.start]; decide
    · rw [args.height]; decide
    · rw [args.rights]; have := can.bound; omega
  · rw [prior]; exact args.grant
  · rw [ite_eq_right set]
    have l0 := args.layout.low (Edit.headWord s b) (by simp)
    have l1 := args.layout.low (Edit.headWord s b + 1) (by simp)
    refine ⟨⟨?_, args.material, ?_, ?_, ?_⟩, ?_, ?_, args.history, by rw [prior]; exact args.fact, ?_, ?_, ?_, ?_⟩
    · rw [kid]; exact active.active next
    · rw [args.rights]; omega
    · rw [args.rights]; exact can.bound
    · refine .inr ⟨?_, args.height, args.start, fun _ => args.global⟩
      rw [kid]; exact active.reusable kind
    · rw [args.profileId]
      intro bc
      rw [show profileWord (sto b s.currentTarget) id = q from active.descriptor]
      exact dep bc
    · rw [ite_eq_left args.height]
      exact ⟨by rw [args.profileId]; exact args.accept, by rw [args.profileId]; exact args.possession⟩
    · rw [args.target]; exact args.inc
    · intro i hi
      show Apart (Edit.headWord s b) i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact ⟨fun e => l0.1 (by rw [← e]; rfl), fun e => l1.1 (by rw [← e]; rfl)⟩
      · exact ⟨fun e => l0.2 (by rw [← e]; rfl), fun e => l1.2 (by rw [← e]; rfl)⟩
    · rw [args.target, prior]; exact args.stamp
    · rw [args.target, args.signer, prior]; exact args.date
  · intro o d al inst
    rw [ite_eq_right set] at inst
    obtain ⟨eff, ⟨c, look⟩, code⟩ := Edit.installedLook al inst args.layout args.shape.target
    have nat : (Nat.toB256 (cdw s 324)).toNat = z := by
      rw [args.hint, toNat_toB256', Nat.mod_eq_of_lt (by have := manager.width; omega)]
    have row : rowView s d z = Edit.liveRow s b c o := by rw [← args.target]; exact look
    have adm : Admitted s d id q := active.keep eff.frame eff.era_eq args.status args.profile
    unfold Edit.Survivor Manager
    rw [nat, row]
    refine ⟨?_, ?_⟩
    · show keyWord s 68 160 % 2 = 1
      rw [args.rights]; exact bit
    · show Active s d (keyWord s 68 0)
      rw [kid]
      exact adm.active (Catalog.PresentFor.kept next dep code)

end Blanc.Lift.FlatSafeOwner.Live.Migration
