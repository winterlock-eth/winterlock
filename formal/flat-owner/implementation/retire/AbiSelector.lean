import FlatV.AbiMemory

/-! The compiler merges four selector bytes into a word whose last 28
bytes already belong to the first argument. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Four selector bytes merged into the top of a word: `(word & (2^224-1)) | sel << 224`. -/
def selWord (sel : Nat) (xs : Bytes) :=
  Nat.toB256 (sel * 2^224) ||| (Nat.toB256 (2^224-1) &&& xs.toB256)

theorem selWord_merge {sel : Nat} {a b : Bytes} (hs : (toU8 (be 4 sel)).toNat = sel) (hb' : sel * 2^224 < 2^256)
    (ha : a.length = 4) (hb : b.length = 28) :
    (selWord sel (a ++ b)).toBytes = toU8 (be 4 sel) ++ b := by
  have full : (toU8 (be 4 sel) ++ b).length = 32 := by rw [List.length_append,hb]; rfl
  have bound : b.toNat < 2^224 := by
    have h := Bytes.toNat_lt b
    rw [hb] at h
    exact h
  have eq : selWord sel (a ++ b) = (toU8 (be 4 sel) ++ b).toB256 := by
    apply B256.toNat_inj
    unfold selWord
    rw [B256.toNat_or,B256.toNat_and,toNat_toB256',toNat_toB256',
      Nat.mod_eq_of_lt hb',
      Nat.mod_eq_of_lt (by decide : 2^224-1 < 2^256),Nat.and_comm, and_low_mask,
      toNat_toB256_of_le (by rw [List.length_append,ha,hb]),
      toNat_toB256_of_le (by rw [full]),toNat_append,toNat_append,hb,
      show 256^28 = (2:Nat)^224 by decide, Nat.mul_comm a.toNat, Nat.mul_add_mod,
      Nat.mod_eq_of_lt bound, hs, Nat.mul_comm sel,← Nat.two_pow_add_eq_or_of_lt bound]
  rw [eq,Bytes.toBytes_toB256_of_length full]

theorem selWord_read {sel : Nat} (hs : (toU8 (be 4 sel)).toNat = sel) (hb' : sel * 2^224 < 2^256)
    {m : Mem} (wf : Mem.Wf m) (i n : Nat) :
    ((m.write i (selWord sel (m.read i 32).1).toBytes).read i (32+n)).1 =
    toU8 (be 4 sel) ++ (m.read (i+4) (28+n)).1 := by
  rw [read_split, read_write_self wf (B256.length_toBytes _).symm,
    read_write_disj wf (Or.inr (by rw [B256.length_toBytes]))]
  have first := read_split m i 4 28
  rw [first,selWord_merge hs hb' (by rw [read_fst,sliceD_length]) (by rw [read_fst,sliceD_length]),
    read_split m (i+4),List.append_assoc]

def selectorBytes := toU8 (be 4 0x4cb63b89)
def selectorWord (xs : Bytes) := selWord 0x4cb63b89 xs

theorem selector_merge {a b : Bytes} (ha : a.length = 4) (hb : b.length = 28) :
    (selectorWord (a ++ b)).toBytes = selectorBytes ++ b :=
  selWord_merge (by decide) (by decide) ha hb

theorem selector_read {m : Mem} (wf : Mem.Wf m) (i n : Nat) :
    ((m.write i (selectorWord (m.read i 32).1).toBytes).read i (32+n)).1 =
    selectorBytes ++ (m.read (i+4) (28+n)).1 :=
  selWord_read (by decide) (by decide) wf i n

end Blanc.Lift.FlatSafeOwner
