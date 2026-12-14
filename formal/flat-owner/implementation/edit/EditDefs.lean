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

def keyWrites := tailAt 72 t_2018_c143
def scopeWrite := tailAt 88 t_2018_c143
def startWrite := tailAt 114 t_2018_c143
def heightWrite := tailAt 140 t_2018_c143
def rightsWrite := tailAt 166 t_2018_c143
def metadata := tailAt 192 t_2018_c143
def events := tailAt 254 t_2018_c143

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

end Blanc.Lift.FlatSafeOwner.Edit
