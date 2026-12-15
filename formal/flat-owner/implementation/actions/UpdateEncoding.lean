import FlatV.UpdateEntryKey
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f n j G pad : Nat} {tag : B256}
    {S : List B256}

/-- The deletion comparison reserves a length word. The event starts at the
free pointer. The same six validated calldata words are encoded in each. -/
theorem encodeCandidate (room : Room M f (j+192+n))
    (near : f+j ≤ M.size+32) (upper : M.size ≤ f+j+63) (al : M.size%32=0)
    (hi : f+j+192 ≤ 65536) (af : (f+j+pad)%32=0) (small : pad<32)
    (fields : Edit.Fits s 68) (stack : S.length ≤ 24) (gas : 5100 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+5100 ∧ m.size=f+j+192+pad ∧ Room m f (j+192+n) ∧
      kec (m.read (f+j) 192).1 = Hk (Edit.editKeyBytes s) ∧ SFunc.RunExact prog s
        (St b (Nat.toB256 (f+j) :: Nat.toB256 68 :: tag :: S) M G) t_331c_c98
        (.returned (St b (Nat.toB256 (f+j+192) :: S) m g)) := by
  obtain ⟨_,⟨m,g,cost,sz,wf,fp,rfl⟩,run⟩ :=
    encodeAt (G:=G-30) (b:=b) (tag:=Nat.toB256 2091)
      (S:=Nat.toB256 (f+j+192) :: Nat.toB256 (f+j) :: Nat.toB256 68 :: tag :: S)
      room.wf room.free room.low (by omega) hi near upper al af small fields (by wroom) (by omega)
  obtain ⟨_,_,eq,_,_,_,bytes⟩ :=
    Edit.encode_key (lenWord:=j) (pad:=0) (n:=n) room (_root_.Blanc.Lift.Init.Member.erase_exact run)
  have read : (m.read (f+j) 192).1 = toU8 (Edit.editKeyBytes s) := by
    have := congrArg Devm.memory eq
    simp only [St.memory] at this
    rw [this]
    exact bytes
  refine ⟨m,g-19,by omega,sz,⟨wf,fp,room.low,room.high⟩,by rw [read,kec_toU8],?_⟩
  rw [show G = G-30+30 by omega]
  owalk 8
  rw [show Nat.toB256 (f+j) + Bytes.toB256 [192] = Nat.toB256 (f+j+192) from add_eq _ 192]
  refine rx_callRet rfl run ?_
  rw [show g = g-19+19 by omega]
  owalk 5
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Update
