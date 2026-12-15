import FlatV.ViewQuery
import FlatV.BundleRow

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {id : Nat} {live : Bundle.Live}

/-- Both guard getters encode the row number immediately after their selector. -/
private theorem request {selector : Bytes} (width : selector.length = 4)
    (data : s.data = selector ++ toU8 (be 32 id)) (small : id < 2^128) :
    cdw s 0 / 2^224 = Bytes.toNat selector ∧ cdw s 4 = id := by
  have first : s.data.sliceD 0 4 0 = selector := by
    rw [data,List.sliceD,List.drop_zero,List.takeD_eq_take _ (by rw [List.length_append,width]; omega)]
    exact List.take_left' width
  have n := Bytes.toNat_lt (s.data.sliceD 4 28 0)
  rw [sliceD_length] at n
  constructor
  · unfold cdw
    rw [show (32:Nat) = 4+28 by rfl,slice_split,first,toNat_append,sliceD_length,Nat.zero_add]
    omega
  have size : (toU8 (be 32 id)).length = 32 := by rw [toU8_length,be_length]
  unfold cdw
  rw [data,List.sliceD,List.drop_left' width,List.takeD_eq_take _ size.ge,
    List.take_of_length_le size.le,← toNat_toB256_of_le size.le,
    toB256_toU8_be,B256.toNat_toB256_of_lt (by omega)]

private theorem word {xs : Bytes} {v : Nat} :
    Bytes.toB256 ((toU8 (be 32 v) ++ xs).sliceD 0 32 0) = Nat.toB256 v := by
  have h : (toU8 (be 32 v)).length = 32 := by rw [toU8_length,be_length]
  rw [List.sliceD,List.drop_zero,List.takeD_eq_take _ (by rw [List.length_append,h]; omega),
    List.take_left' h,toB256_toU8_be]

theorem rowOutput {r : RowData} (profile : live.profile.val = r.id)
    (stamp : live.stamp.val = r.stamp) : Bundle.RowOutput (abiRow r) live := by
  let key := toU8 (be 32 r.id ++ be 32 r.material ++ be 32 r.scope ++ be 32 r.start ++
    be 32 r.height ++ be 32 r.rights)
  have size : key.length = 192 := by
    simp only [key,toU8_length,List.length_append,be_length]
  constructor
  · simp only [abiRow,toU8_length,List.length_append,be_length]
  · simp only [abiRow,toU8_append,List.append_assoc,profile]
    exact word
  rw [abiRow,toU8_append,toU8_append,toU8_append,List.append_assoc,List.append_assoc,stamp]
  change Bytes.toB256 ((key ++ _).sliceD 192 32 0) = _
  rw [List.sliceD,List.drop_left' size]
  exact word

/-- Instantiation of the guard's reply condition for an actual successful
owner implementation frame, including a delegated member frame. -/
theorem guardReply (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data = Bundle.rowInput id) (small : id < 2^128)
    (run : Exec 0 s b (.ok d))
    (profile : live.profile.val = (lookupData (sto b s.currentTarget) id).id)
    (stamp : live.stamp.val = (lookupData (sto b s.currentTarget) id).stamp) :
    Bundle.RowOutput d.output live := by
  obtain ⟨sel,arg⟩ := request (selector:=[0x49,0xdd,0x85,0x10]) rfl data small
  rw [(rowAt image fresh fork sel run).2.2,arg]
  exact rowOutput profile stamp

theorem guardHistoryReply (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (data : s.data = Bundle.historyInput id) (small : id < 2^128)
    (run : Exec 0 s b (.ok d))
    (root : live.root.val = sto b s.currentTarget (mapSlot id 7)) :
    d.output = toU8 (be 32 live.root.val) := by
  obtain ⟨sel,arg⟩ := request (selector:=[0x69,0x76,0xcb,0x67]) rfl data small
  rw [(historyRoot image fresh fork sel run).2.2,arg,root]

end Blanc.Lift.FlatSafeOwner.Views
