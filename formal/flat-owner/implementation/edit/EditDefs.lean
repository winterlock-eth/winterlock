import FlatV.EnrollmentCredential
import FlatV.Guards

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2000000

/- Split the compiler's straight-line row writer at instruction boundaries. -/
open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
elab "walk " n:num " at " h:ident : tactic => do
  for _ in [:n.getNat] do
    unless ← OwnerEvm.Walk.stepTac h do throwError "expected another straight-line step"

def keyWrites := tailAt 72 t_20f0_c143
def scopeWrite := tailAt 88 t_20f0_c143
def startWrite := tailAt 114 t_20f0_c143
def heightWrite := tailAt 140 t_20f0_c143
def rightsWrite := tailAt 166 t_20f0_c143
def metadata := tailAt 192 t_20f0_c143
def events := tailAt 254 t_20f0_c143

structure KeyAt (s : Sevm) (m : Mem) (ptr off : Nat) : Prop where
  id : mword m ptr = Nat.toB256 (keyWord s off 0)
  material : mword m (ptr+32) = Nat.toB256 (keyWord s off 32)
  account : mword m (ptr+64) = Nat.toB256 (keyWord s off 64)
  first : mword m (ptr+96) = Nat.toB256 (keyWord s off 96)
  depth : mword m (ptr+128) = Nat.toB256 (keyWord s off 128)
  mask : mword m (ptr+160) = Nat.toB256 (keyWord s off 160)

structure Fits (s : Sevm) (off : Nat) : Prop where
  account : keyWord s off 64 < 2^160
  first : keyWord s off 96 < 2^64
  depth : keyWord s off 128 < 2^8
  mask : keyWord s off 160 < 2^8

theorem KeyAt.transport {s : Sevm} {m n : Mem} {f ptr off : Nat}
    (h : KeyAt s m ptr off) (keep : Keeps m n f) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ f) :
    KeyAt s n ptr off := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g

/-- The installation code consumes a six-word key from memory. Edits
copy a calldata tuple while reset constructs the manager key directly. -/
structure MemoryKey (m : Mem) (ptr : Nat) (fields : Nat → Nat) : Prop where
  id : mword m ptr = Nat.toB256 (fields 0)
  material : mword m (ptr+32) = Nat.toB256 (fields 32)
  account : mword m (ptr+64) = Nat.toB256 (fields 64)
  first : mword m (ptr+96) = Nat.toB256 (fields 96)
  depth : mword m (ptr+128) = Nat.toB256 (fields 128)
  mask : mword m (ptr+160) = Nat.toB256 (fields 160)

/-- The group update consumes the same six in-memory fields for an
ordinary edit and the initial manager installed by reset. -/
def fieldBytes (fields : Nat → Nat) :=
  be 32 (fields 0) ++ be 32 (fields 32) ++ be 32 (fields 64) ++
  be 32 (fields 96) ++ be 32 (fields 128) ++ be 32 (fields 160)

structure Widths (fields : Nat → Nat) : Prop where
  account : fields 64 < 2^160
  first : fields 96 < 2^64
  depth : fields 128 < 2^8
  mask : fields 160 < 2^8

theorem MemoryKey.transport {m n : Mem} {f ptr : Nat} {fields : Nat → Nat}
    (h : MemoryKey m ptr fields) (keep : Keeps m n f) (lo : 128 ≤ ptr) (hi : ptr+192 ≤ f) :
    MemoryKey n ptr fields := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [keep _ (by omega) (by omega)]
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact g

theorem KeyAt.generic {s : Sevm} {m : Mem} {ptr off : Nat} (h : KeyAt s m ptr off) :
    MemoryKey m ptr (keyWord s off) := ⟨h.id,h.material,h.account,h.first,h.depth,h.mask⟩

theorem Fits.generic {s : Sevm} {off : Nat} (h : Fits s off) : Widths (keyWord s off) :=
  ⟨h.account,h.first,h.depth,h.mask⟩

end Blanc.Lift.FlatSafeOwner.Edit
