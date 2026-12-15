import FlatV.MigrationRotate

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

variable {q : Profile}

def successor (s : Sevm) (b : Devm) := Edit.expectedRow s (words s b)

/-- A replacement preserves the manager's rights and scope. The profile,
material and registration stamp returned here are the ones the next
configuration approval must use. -/
structure Replaced (s : Sevm) (b d : Devm) (z : Nat) (r : RowData) (id : Nat)
    (q : Profile) : Prop where
  current : Holds s d z (successor s b) q
  profileId : (successor s b).id = id
  material : (successor s b).material = cdw s 100
  stamp : (successor s b).stamp ≠ 0
  history : words s d (mapSlot z 7) =
    Edit.dateHash (words s b (mapSlot z 7)) (successor s b).stamp s.benvStat.number
  dated : words s d (mapSlot z 7) ≠ 0
  scope : (successor s b).scope = r.scope
  rights : (successor s b).rights = r.rights
  oldClear : words s d (mapSlot r.id 6) % 256 = 0

theorem rotate (args : Rotation s b z r id) (manager : Holds s b z r p)
    (can : CanRotate r) (active : Admitted s b id q) (kind : q.oneTime = false)
    (old : Present b p) (next : Present b q) (nz : id ≠ 0) :
    ∃ d, Success s b d ∧ Edit.Authorizations s b ∧ Replaced s b d z r id q := by
  have ready := args.prepare manager can active kind old next nz
  have h := args.call
  obtain ⟨post,⟨run⟩,_,result,unique⟩ :=
    Update.succeeds h.image h.fresh h.fork h.value h.selector ready h.budget
  have set : cdw s 68 ≠ 0 := by rw [args.profileId]; exact nz
  rw [ite_eq_right set] at result
  have live := result.1.live args.layout
  have after : Admitted s post id q :=
    active.keep (outside := Edit.Untouched s b) live.frame args.layout.era
      args.protect.admission args.protect.tombstone args.protect.profile
  have profileId : (successor s b).id = id := args.profileId
  have rights : (successor s b).rights = r.rights := args.rights
  have eq := live.live
  have history := live.history
  have dated := live.dated
  dsimp only [Edit.predecessor] at history
  rw [args.target,args.signer] at history
  rw [args.target] at eq dated
  refine ⟨post,⟨⟨run⟩,unique⟩,result.2,⟨manager.width,eq,?_,?_⟩,profileId,rfl,live.stamp,
    history,dated,args.global.trans can.global.symm,rights,?_⟩
  · rw [rights]; exact manager.manage
  · rw [profileId]; exact after
  · unfold words
    rw [live.frame _ args.oldMark]
    exact manager.admitted.gate.unretired

end Blanc.Lift.FlatSafeOwner.Live.Migration
