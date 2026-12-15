import FlatV.RetireAnswer
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- ABI argument area, including the actual CALLDATACOPY and trailing zero. -/
def encodeArgs (s : Sevm) (m : Mem) (start dep params key digest idx height ptr len : B256) : Mem :=
  let m := m.write start.toNat (dep &&& Nat.toB256 (2^160-1)).toBytes
  let m := m.write (start + Nat.toB256 32).toNat params.toBytes
  let m := m.write (start + Nat.toB256 64).toNat key.toBytes
  let m := m.write (start + Nat.toB256 96).toNat digest.toBytes
  let m := m.write (start + Nat.toB256 128).toNat (idx &&& Nat.toB256 (2^64-1)).toBytes
  let m := m.write (start + Nat.toB256 160).toNat (height &&& Nat.toB256 255).toBytes
  let m := m.write (start + Nat.toB256 192).toNat (Nat.toB256 224).toBytes
  let m := m.write (start + Nat.toB256 224).toNat len.toBytes
  let m := m.write (start + Nat.toB256 256).toNat (s.data.sliceD ptr.toNat len.toNat 0)
  m.write (Nat.toB256 256 + (len + start)).toNat (Nat.toB256 0).toBytes

def endOfArgs (start len : B256) :=
  (Nat.toB256 (2^256-32) &&& (len + Nat.toB256 31)) + start + Nat.toB256 256

theorem encoded {start dep params key digest idx height ptr len : B256}
    (run : SFunc.Run prog s (St b (start :: len :: ptr :: height :: idx :: digest :: key :: params :: dep :: tag :: S) M G)
      t_3888_c108 (.returned d)) :
    ∃ g, d = St b (endOfArgs start len :: S) (encodeArgs s M start dep params key digest idx height ptr len) g := by
  have p := run.cut
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp only [List.set] at eq
  cases eq
  exact ⟨_,rfl⟩

end Blanc.Lift.FlatSafeOwner
