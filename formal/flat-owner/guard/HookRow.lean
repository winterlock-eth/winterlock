import FlatV.HookAlloc
import FlatV.GuardBytes

namespace Blanc.Lift.FlatTransactionGuard.Hook.Row
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}
    {profile stamp : Guard.Word}

structure Record (m : Mem) (ptr n : Nat) (profile stamp : Guard.Word) : Prop where
  room : Room m (ptr+320) n
  key : mword m ptr = Nat.toB256 (ptr+128)
  profileWord : mword m (ptr+128) = Nat.toB256 profile.val
  stampWord : mword m (ptr+32) = Nat.toB256 stamp.val

private theorem restore (w : B256) : Bytes.toB256 (w.toBytes.sliceD 0 32 0) = w := by
  rw [List.sliceD,List.drop_zero,List.takeD_eq_take _ (by rw [B256.length_toBytes]),
    List.take_of_length_le (by rw [B256.length_toBytes]),B256.toB256_toBytes]

/-- Only the first and seventh ABI words enter policy. The compiler
validates and copies the other fields before it permits this read. -/
theorem decode {last : B256}
    (room : Room M (f+288) (128+(192+n))) (lo : 128 ≤ f)
    (id : mword M f = Nat.toB256 profile.val)
    (digest : mword M (f+192) = Nat.toB256 stamp.val)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: last :: tag :: S) M G) t_111d_c39 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+288) :: S) m gas ∧ Record m (f+288) n profile stamp := by
  have high := room.high
  have wf := room.wf
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=54) (by decide) rfl p
  obtain ⟨_,rfl⟩ := row room a
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=55) (by decide) rfl p
  have left : Room (allocate M (f+288+128)) (f+288+128) (192+n) := by
    unfold allocate
    exact ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  obtain ⟨_,rfl⟩ := key left a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=56) (by decide) rfl p
  obtain ⟨_,rfl⟩ := addressOK a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=57) (by decide) rfl p
  obtain ⟨_,_,rfl⟩ := read64 a
  iterate 2
    ow at p
    obtain ⟨_,_,a,p⟩ := enter (k:=58) (by decide) rfl p
    obtain ⟨_,rfl⟩ := byteOK a
  iterate 2
    ow at p
    obtain ⟨_,_,a,p⟩ := enter (k:=57) (by decide) rfl p
    obtain ⟨_,_,rfl⟩ := read64 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  unfold allocate at eq
  onorm at eq
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_,?_,?_⟩
  all_goals try unfold mword
  all_goals mem_simp
  · rw [Nat.sub_self,restore]
    exact id
  · rw [Nat.sub_self,restore]
    exact digest

end Blanc.Lift.FlatTransactionGuard.Hook.Row
