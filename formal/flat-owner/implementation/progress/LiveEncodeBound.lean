import FlatV.RetireEncode
import OwnerEvm.Fwd

namespace Blanc.Lift.FlatSafeOwner.Live.Arguments
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {M : Mem} {dep params key digest idx height ptr len : B256}

def padIndex (len : B256) := (Nat.toB256 256 + (len + Nat.toB256 2916)).toNat
def afterCopy (len : B256) := memExtSize 3200 3172 len.toNat
def afterPad (len : B256) := memExtSize (afterCopy len) (padIndex len) 32
def copyCharge (len : B256) := gVerylow + gasCopy * ceilDiv len.toNat 32 +
  (calculateMemoryGasCost (afterCopy len) - calculateMemoryGasCost 3200)
def padCharge (len : B256) := 3 +
  (calculateMemoryGasCost (afterPad len) - calculateMemoryGasCost (afterCopy len))

theorem afterCopy_align (len : B256) : afterCopy len % 32 = 0 :=
  memExtSize_32 (by decide : 3200%32 = 0) _ _

theorem encoded_size (size : M.size = 2880) :
    (encodeArgs s M (Nat.toB256 2916) dep params key digest idx height ptr len).size =
      afterPad len := by
  unfold encodeArgs
  refine Mem.size_write_of_size ?_ (afterCopy_align len) (B256.length_toBytes _)
  refine Mem.size_write_of_size (n := 3200) ?_ (by decide) (sliceD_length _ _ _ _)
  simp only [Mem.size_write_word_at,size]
  decide

private theorem index (bound : len.toNat ≤ 32768) : padIndex len = 3172 + len.toNat := by
  unfold padIndex
  rw [B256.toNat_add,B256.toNat_add]
  change (256 + ((len.toNat + 2916) % 2^256)) % 2^256 = _
  omega

private theorem cost {n : Nat} (hi : n ≤ 37000) : calculateMemoryGasCost n ≤ 7000 := by
  have lim : ceilDiv n 32 ≤ 1157 := by unfold ceilDiv; split <;> omega
  have sq := Nat.mul_le_mul lim lim
  simp only [calculateMemoryGasCost,gMemory,Nat.pow_two]
  omega

private theorem within {n i k : Nat} (init : n ≤ 36000) (endWord : i+k ≤ 35972) :
    memExtSize n i k ≤ 36000 := by
  unfold memExtSize ceilDiv
  simp only [Nat.max_def]
  split_ifs <;> omega

theorem bounded (bound : len.toNat ≤ 32768) :
    copyCharge len + padCharge len + 266 ≤ 20000 ∧ afterPad len % 32 = 0 ∧
      (endOfArgs (Nat.toB256 2916) len).toNat ≤ afterPad len ∧ afterPad len ≤ 37000 := by
  have copy : afterCopy len ≤ 36000 := within (by decide) (by omega)
  have last : afterPad len ≤ 36000 := within copy (by rw [index bound]; omega)
  have cap := cost (by omega : afterCopy len ≤ 37000)
  have final := cost (by omega : afterPad len ≤ 37000)
  refine ⟨?_,memExtSize_32 (afterCopy_align len) _ _,?_,by omega⟩
  · have cl : ceilDiv len.toNat 32 ≤ 1024 := by unfold ceilDiv; split <;> omega
    simp only [copyCharge,padCharge,gVerylow,gasCopy]
    omega
  have low : padIndex len + 32 ≤ afterPad len :=
    (OwnerEvm.memExtSize_ge (afterCopy len) (padIndex len) 32).resolve_right (by decide)
  rw [index bound] at low
  unfold endOfArgs
  rw [B256.toNat_add,B256.toNat_add,B256.toNat_and]
  have h : (Nat.toB256 (2^256-32)).toNat &&& (len + Nat.toB256 31).toNat ≤ (len + Nat.toB256 31).toNat := Nat.and_le_right
  have le : (len + Nat.toB256 31).toNat ≤ len.toNat + 31 := by
    rw [B256.toNat_add]; exact Nat.mod_le _ _
  rw [show (Nat.toB256 2916).toNat = 2916 by decide,show (Nat.toB256 256).toNat = 256 by decide]
  simp only [Nat.lo]
  omega

end Blanc.Lift.FlatSafeOwner.Live.Arguments
