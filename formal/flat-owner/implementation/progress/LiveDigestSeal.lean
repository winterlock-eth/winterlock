import FlatV.LiveMemory
import FlatV.DigestMemory

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b : Devm} {M : Mem} {f n G δ : Nat} {S : List B256}
  {F : SFunc} {P : Outcome → Prop}

def hashBuffer (F : SFunc) : SFunc :=
  .next (.push [0x40] (by decide)) (.next (.reg .mload) (.next (.push [0x20] (by decide))
  (.next (.reg (.dup 1)) (.next (.reg (.dup 3)) (.next (.reg .sub) (.next (.reg .sub)
  (.next (.reg (.dup 1)) (.next (.reg .mstore) (.next (.reg (.swap 0))
  (.next (.push [0x40] (by decide)) (.next (.reg .mstore) (.next (.reg (.dup 0))
  (.next (.reg .mload) (.next (.reg (.swap 0)) (.next (.push [0x20] (by decide))
  (.next (.reg .add) (.next (.reg .keccak256) F)))))))))))))))))

/-- Finalize the length and free pointer, then hash the payload. This
instruction sequence occurs for both the statement and its domain. -/
theorem hash_value (size : M.size = f+32+n+δ) (wf : Mem.Wf M)
    (low : 128 ≤ f) (hi : f+32+n ≤ 100000) (al : M.size%32=0)
    (fp : mword M 64 = Nat.toB256 f) (stack : S.length ≤ 48)
    (gas : 81+6*ceilDiv n 32 ≤ G)
    (tail : ∀ (m : Mem) (word : B256) (g : Nat), m.size = M.size → Mem.Wf m →
      mword m 64 = Nat.toB256 (f+32+n) → G ≤ g+(81+6*ceilDiv n 32) →
      word = Nat.toB256 (kec (M.read (f+32) n).1) → Keeps M m f →
      Reaches prog s (St b (word :: S) m g) F P) :
    Reaches prog s (St b (Nat.toB256 (f+32+n) :: S) M G) (hashBuffer F) P := by
  let m1 := M.write f (Nat.toB256 n).toBytes
  let m2 := m1.write 64 (Nat.toB256 (f+32+n)).toBytes
  have sz1 : m1.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have sz2 : m2.size = M.size := Mem.size_write_word_of_le sz1 (by omega)
  have length : mword m2 f = Nat.toB256 n := by unfold m2 m1 mword; mem_simp
  have free : mword m2 64 = Nat.toB256 (f+32+n) := by unfold m2 m1 mword; mem_simp
  have sub : Nat.toB256 (f+32+n) - Nat.toB256 f - Bytes.toB256 [32] = Nat.toB256 n := by
    change _ - Nat.toB256 32 = _
    rw [sub_eq,sub_eq]
    apply B256.toNat_inj
    rw [toNat_toB256',toNat_toB256']
    omega
  fpay (30+6*ceilDiv n 32+51)
  fwalk 1
  fby rx_mloadN (i' := 64) rfl rfl al (by omega) fp (by wroom)
  fwalk 6
  rw [sub]
  fby rx_mstoreN (i' := f) (c := 3) (M' := m1)
    (by onorm) rfl (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (c := 3) (M' := m2)
    rfl sz1 (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 1
  fby rx_mloadN (i' := f) (v := Nat.toB256 n) (by onorm) sz2 al (by omega) length (by wroom)
  fwalk 3
  fby rx_keccakN (i' := f+32) (sz' := n) (c := 30+6*ceilDiv n 32)
    (by onorm;omega) (by onorm) sz2 al (by omega) rfl rfl (by wroom)
  refine tail m2 _ _ sz2 (by unfold m2 m1; mem_disch) free (by omega) ?_ ?_
  · unfold m2 m1
    rw [keccak_eq]
    mem_simp
  · intro j l h
    unfold m2 m1 mword
    mem_simp

theorem hash_buffer (size : M.size = f+32+n+δ) (wf : Mem.Wf M)
    (low : 128 ≤ f) (hi : f+32+n ≤ 65536) (al : M.size%32=0)
    (fp : mword M 64 = Nat.toB256 f) (stack : S.length ≤ 48)
    (gas : 81+6*ceilDiv n 32 ≤ G)
    (tail : ∀ (m : Mem) (word : B256) (g : Nat), m.size = M.size → Mem.Wf m →
      mword m 64 = Nat.toB256 (f+32+n) → G ≤ g+(81+6*ceilDiv n 32) →
      Reaches prog s (St b (word :: S) m g) F P) :
    Reaches prog s (St b (Nat.toB256 (f+32+n) :: S) M G) (hashBuffer F) P := by
  exact hash_value size wf low (by omega) al fp stack gas
    fun m word g s w p c _ _ => tail m word g s w p c

end Blanc.Lift.FlatSafeOwner.Live
