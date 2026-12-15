import FlatV.InitHead
import FlatV.InitRowFull
import FlatV.EditLive

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift Flat.Storage FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (cell Distinct stamp Writes)
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b d : Devm} {pk : Nat} {p : Profile}

/-- The final five writes establish the entire constructor image, including
the unused high bits of the two packed row words. -/
theorem complete (before : Staged s b p pk 5) (dis : Distinct s p pk)
    (written : Edit.WrittenFields s b d (FlatSafeOwner.mapSlot 0 3) (initialFields (profileHash p) pk)
      (stamp s p pk) 0)
    (full : FullWords s b d (FlatSafeOwner.mapSlot 0 3) (initialFields (profileHash p) pk) 0) :
    Writes s d p pk := by
  let k := FlatSafeOwner.mapSlot 0 3
  have era : words s b 0 = 1 := before.read dis 4 rfl
  have perm : words s d (k+2) = 3 * 2^232 := full.permissions
    (before.unwritten dis 2 rfl) rfl rfl rfl rfl
  have tag : words s d (k+4) = 1 := full.tag (before.unwritten dis 0 rfl) (by rw [era]; rfl) rfl
  have row := written.readBack
  have id : words s d k = profileHash p := congrArg RowData.id row
  have key : words s d (k+1) = pk := congrArg RowData.material row
  have mark : words s d (k+3) = stamp s p pk := congrArg RowData.stamp row
  change Staged s d p pk 0
  apply before.extend (m := 0)
    (xs := [cell (k+4) 1,cell (k+3) (stamp s p pk),cell (k+2) (3 * 2^232),
      cell (k+1) pk,cell k (profileHash p)]) rfl
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp only [cell,slot_mod,perm,tag,id,key,mark]
  intro j miss
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or,cell] at miss
  apply written.other
  intro i hi
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl
  · exact miss.2.2.2.2
  · exact miss.2.2.2.1
  · exact miss.2.2.1
  · exact miss.2.1
  exact miss.1

end Blanc.Lift.Init.Member
