import FlatV.RetireEncode

/-! Address arithmetic of the dynamic ABI allocation. The last MSTORE zeros
32 bytes beyond the proof. Only the prefix up to the rounded end is sent. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {M : Mem} {f n : Nat} {dep params key digest idx height ptr len : B256}

def pad (l : Nat) := (32 - l % 32) % 32
/-- Length word, selector, eight ABI words, maximum proof and full zero store. -/
def abiSpace := 32 + 4 + 256 + 32768 + 32

theorem end_word (f : Nat) (len : B256) (cap : len.toNat ≤ 32768) :
    endOfArgs (Nat.toB256 (f+36)) len = Nat.toB256 (f+292+len.toNat+pad len.toNat) := by
  let l := len.toNat
  have x : (2^256-32) &&& (l+31) = l + pad l := by
    rw [show 2^256-32 = (2^251-1)*2^5 by decide, Nat.and_comm, and_mask]
    unfold pad l
    omega
  rw [endOfArgs_eq]
  rw [← toB256_toNat len,add_eq,and_eq,Nat.mod_eq_of_lt (by decide : 2^256-32 < 2^256),
    Nat.mod_eq_of_lt (by omega : len.toNat+31 < 2^256),x,add_eq,add_eq,toB256_toNat]
  unfold l
  congr 1
  omega

theorem args_room (room : Room M f (abiSpace+n)) (cap : len.toNat ≤ 32768) :
    Room (encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len) f (abiSpace+n) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold abiSpace at hi
  rw [encodeArgs_eq]
  rw [show len + Nat.toB256 (f+36) = Nat.toB256 (len.toNat+(f+36)) by rw [← add_eq len.toNat (f+36),toB256_toNat]]
  onorm
  refine ⟨by mem_disch,?_,lo,hi⟩
  mem_simp
  exact fp

theorem args_keep (room : Room M f (abiSpace+n)) (cap : len.toNat ≤ 32768) :
    Keeps M (encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len) f := by
  obtain ⟨wf,_,lo,hi⟩ := room
  unfold abiSpace at hi
  rw [encodeArgs_eq]
  rw [show len + Nat.toB256 (f+36) = Nat.toB256 (len.toNat+(f+36)) by rw [← add_eq len.toNat (f+36),toB256_toNat]]
  intro i l h
  unfold mword
  onorm
  mem_simp

theorem image_room (room : Room M f (abiSpace+n)) (cap : len.toNat ≤ 32768) :
    let m := callImage M (endOfArgs (Nat.toB256 (f+36)) len)
    ∃ g, Room m g n ∧ f ≤ g ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold abiSpace at hi
  rw [end_word f len cap]
  unfold callImage prepareCall
  simp only [fp]
  onorm
  refine ⟨f+292+len.toNat+pad len.toNat,⟨by mem_disch,?_,by omega,by unfold pad; omega⟩,by omega,?_⟩
  · mem_simp
  intro i l h
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner
