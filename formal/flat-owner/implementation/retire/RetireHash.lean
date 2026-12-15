import FlatV.RetireCalls

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

def mapSlot (key base : Nat) := Hk (be 32 key ++ be 32 base)
def headSlot (era group : Nat) := mapSlot group (mapSlot era 2)

/-- The compiler overwrites both halves of scratch memory immediately before
hashing. Even a helper with otherwise unspecified memory cannot affect this. -/
theorem scratch (m : Mem) (x y : Nat) :
    kec (((m.write 0 (Nat.toB256 x).toBytes).write 32 (Nat.toB256 y).toBytes).read 0 64).1 =
      mapSlot x y := by
  let a := (Nat.toB256 x).toBytes
  let b := (Nat.toB256 y).toBytes
  have ha : a.length = 32 := B256.length_toBytes _
  have hb : b.length = 32 := B256.length_toBytes _
  have window : (((m.write 0 a).write 32 b).read 0 64).1 = a ++ b := by
    obtain ⟨A,hA,hla,_,first,_⟩ := Blanc.Lift.Mem.write_base m 0 (ys := a) (by aesop)
    obtain ⟨B,hB,hlb,_,_,before⟩ := Blanc.Lift.Mem.write_base (m.write 0 a) 32 (ys := b) (by aesop)
    simp only [Mem.read, Array.sliceD_eq_map]
    apply List.ext_getElem
    · simp [ha,hb]
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    rw [List.getElem_map, List.getElem_range, Nat.zero_add, hB, Array.getD_writeD 0 _ _ _ _ hlb]
    by_cases small : i < a.length
    · rw [ite_eq_right (by omega), before i (by omega), hA, Array.getD_writeD 0 _ _ _ _ hla,
        ite_eq_left (by omega), Nat.sub_zero, List.getD_eq_getElem _ _ small, List.getElem_append_left small]
    · rw [ite_eq_left (by omega), List.getElem_append_right (by omega), ← ha,
        List.getD_eq_getElem _ _ (by omega)]
  change kec (((m.write 0 a).write 32 b).read 0 64).1 = _
  rw [window]
  simp only [a,b,toBytes_toB256, ← toU8_append, kec_toU8, mapSlot]

end Blanc.Lift.FlatSafeOwner
