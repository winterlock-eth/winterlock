import FlatV.MigrationRotate

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p q : Profile}

/-- A replacement keeps the manager's rights and scope. The row `rowView s d z`
read after the edit (its profile, material and registration stamp) is the one the
next configuration approval must use. -/
structure Replaced (s : Sevm) (b d : Devm) (z : Nat) (r : RowData) (id : Nat) (q : Profile) : Prop where
  current : Holds s d z (rowView s d z) q
  profileId : (rowView s d z).id = id
  material : (rowView s d z).material = keyWord s 68 32
  stamp : (rowView s d z).stamp ≠ 0
  history : words s d (mapSlot z 6) =
    Edit.dateHash (Edit.historyOf s b z) (rowView s d z).stamp s.benvStat.time.toNat
  dated : words s d (mapSlot z 6) ≠ 0
  scope : (rowView s d z).scope = r.scope
  rights : (rowView s d z).rights = r.rights
  oldClear : words s d (mapSlot r.id 5) / 2^64 % 256 = 0

theorem rotate (args : Rotation s b z r id) (manager : Holds s b z r p)
    (can : CanRotate r) (active : Admitted s b id q) (kind : q.oneTime = false)
    (next : PresentFor b id q) (nz : id ≠ 0) :
    ∃ d, Success s b d ∧ Edit.Answer s b ∧ Replaced s b d z r id q := by
  have ready := args.prepare manager can active kind next nz
  have h := args.call
  obtain ⟨post, ⟨run⟩, _, answer, result, unique⟩ :=
    Update.succeeds h.image h.fresh h.fork h.value h.selector ready h.budget
  have set : cdw s 68 ≠ 0 := by rw [args.profileId]; exact nz
  rw [ite_eq_right set] at result
  obtain ⟨o, applied⟩ := result
  have live := applied.live args.layout args.shape.target
  obtain ⟨o', c, al, _, look, stampNz, dated, datedNz, _, _, _⟩ := live.live
  have row : rowView s post z = Edit.liveRow s b c o' := by rw [← args.target]; exact look
  have kid : keyWord s 68 0 = id := args.profileId
  have adm : Admitted s post id q :=
    active.keep live.head.frame live.head.era_eq args.status args.profile
  have hd := dated
  rw [Update.historyOf_alike al args.own, args.signer, args.target] at hd
  have hz := datedNz
  rw [args.target] at hz
  refine ⟨post, ⟨⟨run⟩, unique⟩, answer, ⟨manager.width, rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [row]; show keyWord s 68 160 % 2 = 1; rw [args.rights]; exact manager.manage
  · rw [row]; show Admitted s post (keyWord s 68 0) q; rw [kid]; exact adm
  · rw [row]; exact kid
  · rw [row]; rfl
  · rw [row]; exact stampNz
  · unfold words; rw [row]; exact hd
  · exact hz
  · rw [row]; show keyWord s 68 64 = r.scope; rw [args.global, can.global]
  · rw [row]; exact args.rights
  · unfold words
    rw [live.head.frame _ args.oldMark]
    exact manager.admitted.gate.unretired

end Blanc.Lift.FlatSafeOwner.Live.Migration
