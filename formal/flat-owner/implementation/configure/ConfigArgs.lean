import FlatV.ConfigCalls

/-! The calldata of `configure(uint128,(address,bytes32,address,bytes32,bytes32,bool),bool,
(uint64,bytes),uint128)`: the signer at 4, the six-word profile at 36, the flag at 228, the
offset of `Signed` at 260 and the survivor at 292. `Signed{uint64 deadline; bytes proof}`
starts at `4 + cdw 260`: the deadline word, then the proof's offset relative to that start. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false

def selector : Nat := 0x16f034f5

/-- The submitted profile, read directly from calldata. -/
def proposed (s : Sevm) : Profile :=
  ⟨cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164, decide (cdw s 196 ≠ 0)⟩

/-- The start of the `Signed` argument. -/
def configSigned (s : Sevm) := 4 + cdw s 260
/-- `signed.deadline`. -/
def configDeadline (s : Sevm) := cdw s (configSigned s % 2^256)
/-- `signed.proof`: its length word and data pointer, and the bytes. -/
def configLen (s : Sevm) :=
  Nat.toB256 (cdw s ((configSigned s + cdw s ((configSigned s + 32) % 2^256)) % 2^256))
def configPtr (s : Sevm) := Nat.toB256 (configSigned s + cdw s ((configSigned s + 32) % 2^256) + 32)
def configProof (s : Sevm) := s.data.sliceD (configPtr s).toNat (configLen s).toNat 0

end Blanc.Lift.FlatSafeOwner.Config
