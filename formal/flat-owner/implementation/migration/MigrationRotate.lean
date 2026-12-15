import FlatV.MigrationConfig

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

variable {q : Profile}

/-- Inputs for the self-edit. No manager status, profile admission or
successful execution is assumed for the edited book. -/
structure Rotation (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (id : Nat) : Prop where
  call : Entry s b Edit.selector 7500000
  signer : cdw s 4 = z
  target : cdw s 36 = z
  hint : cdw s 324 = z
  head : 356 ≤ s.data.length
  first : SliceFits s 260
  second : SliceFits s 292
  profileId : cdw s 68 = id
  material : cdw s 100 ≠ 0
  global : cdw s 132 = 0
  start : cdw s 164 = 0
  height : cdw s 196 = 0
  rights : cdw s 228 = r.rights
  counter : Edit.countAt (cdw s 36) (words s b) < 2^64
  grant : Approval s b r.id r.material 0 r.height
    (Nat.toB256 (Edit.editHash s (words s b) 0)) (Edit.slicePtr s 260) (Edit.sliceLen s 260)
  accept : Approval s b id (cdw s 100) 0 0
    (Nat.toB256 (Edit.editHash s (words s b) 1)) (Edit.slicePtr s 292) (Edit.sliceLen s 292)
  fact : Edit.factHash 1 r.id ≠ 0
  possession : Edit.factHash 2 id ≠ 0
  stamp : Update.stamp s (cdw s 36) (keyWord s 68) (words s b) (words s b) r.stamp
    (Edit.factHash 1 r.id) (Edit.factHash 2 id) ≠ 0
  date : Edit.dateHash (words s b (mapSlot z 7))
    (Update.stamp s (cdw s 36) (keyWord s 68) (words s b) (words s b) r.stamp
      (Edit.factHash 1 r.id) (Edit.factHash 2 id)) s.benvStat.number ≠ 0
  layout : Edit.Separated s b
  protect : Update.SafeProfile (cdw s 36) (words s b) id
  oldMark : Edit.Untouched s b (mapSlot r.id 6)

structure CanRotate (r : RowData) : Prop where
  rotate : r.rights &&& 2 ≠ 0
  bound : r.rights ≤ 32
  global : r.scope = 0

theorem Admitted.reusable (a : Admitted s b id p) (kind : p.oneTime = false) :
    oneTimeByte s b id = 0 := by
  rw [← a.descriptor] at kind
  simp only [evmProfile,oneTime,Field.read,profiles,atOffset,Nat.mul_zero,pow_zero,
    Nat.div_one,decide_eq_false_iff_not,ne_eq,not_not] at kind
  exact kind

theorem Rotation.prepare (args : Rotation s b z r id) (manager : Holds s b z r p)
    (can : CanRotate r) (active : Admitted s b id q) (kind : q.oneTime = false)
    (old : Present b p) (next : Present b q) (nz : id ≠ 0) : Update.Prepared s b := by
  obtain ⟨curr,eq⟩ := manager.current
  have mask : cdw s 228 < 256 := by rw [args.rights]; have := can.bound; omega
  have bit : (cdw s 228).testBit 0 = true := by rw [args.rights]; exact manager.manage
  have allowed : Edit.Allowed s b := by
    have self := args.signer.trans args.target.symm
    have prior : Edit.lookup s b 4 = r := by
      unfold Edit.lookup; rw [args.signer]; exact manager.live
    simp only [Edit.Allowed,ite_eq_left self,prior]
    exact ⟨can.rotate,args.rights,args.global.trans can.global.symm⟩
  have enabled := active.enabled next
  have fits : Edit.Fits s 68 := by
    refine ⟨?_,?_,?_,mask⟩
    · change cdw s 132 < 2^160; rw [args.global]; decide
    · change cdw s 164 < 2^64; rw [args.start]; decide
    · change cdw s 196 < 2^8; rw [args.height]; decide
  refine ⟨args.call.write,args.head,args.first,args.second,args.call.limit,?_,?_,?_,?_,
    fits,allowed,?_,?_⟩
  · rw [args.signer]; exact curr
  · rw [args.signer,eq]; exact manager.admitted.enabled old
  · rw [args.target]; exact curr.width
  · rw [args.hint]; exact curr.width
  · rw [args.signer,eq]; exact args.grant
  rw [ite_eq_right (show cdw s 68 ≠ 0 by rw [args.profileId]; exact nz)]
  refine ⟨by rw [args.profileId]; exact enabled,args.material,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at bit
    contradiction
  · rw [args.rights]; exact can.bound
  · refine .inr ⟨?_,args.height,args.start,fun _ => args.global⟩
    change oneTimeByte s b (cdw s 68) = 0
    rw [args.profileId]; exact active.reusable kind
  · exact fun h => False.elim (h args.height)
  · intro _; rw [args.profileId]; exact ⟨args.accept,args.possession⟩
  rw [ite_eq_left args.height,args.profileId]
  have separate : ∀ i, i < 2 → 1 % 2^256 ≠ (Edit.installHead (cdw s 36) (words s b)+i) % 2^256 := by
    intro i hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact args.layout.plan.1
    · exact args.layout.plan.2.1
  refine ⟨args.counter,?_,?_,?_,.inl ⟨args.hint.trans args.target.symm,bit,by rw [args.profileId]; exact enabled,by rw [args.profileId]; exact args.protect⟩⟩
  · rw [args.signer,eq]; exact args.fact
  · rw [args.signer,eq]
    exact Update.stamp_pre separate args.stamp
  · rw [args.signer,eq]
    exact Update.date_pre separate args.date

end Blanc.Lift.FlatSafeOwner.Live.Migration
