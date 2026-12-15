import FlatV.EditFront

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false

def pos (s : Sevm) := (slicePtr s 36).toNat
def size (s : Sevm) := (sliceLen s 36).toNat
def row (s : Sevm) := cdw s (pos s)
def kind (s : Sevm) := cdw s (pos s + 32)
def start (s : Sevm) := if kind s = 2 then 128 else 416
def proofPtr (s : Sevm) := pos s + start s
def proofLen (s : Sevm) := cdw s (pos s + (start s - 32))
def nonce (s : Sevm) := cdw s (pos s + 352)
def account (s : Sevm) := s.caller.toB256.toNat
def flag (s : Sevm) := Nat.toB256 (if kind s = 2 then 1 else 0)

end Blanc.Lift.FlatSafeOwner.Sign
