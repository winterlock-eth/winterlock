import OwnerEvm.Be

/-! Shared Solidity registration words used in the owner and guard proofs. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open OwnerEvm
set_option autoImplicit false

def factHash (role profile : Nat) :=
  Hk (be 32 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e ++
    be 32 role ++ be 32 profile)

def bindHash (prior contextHashValue authority extra : Nat) :=
  Hk (be 32 0x202384909ba21247dcd5fdd05e078e71c86b7fc160060c939377e2356dd9ed02 ++
    be 32 prior ++ be 32 contextHashValue ++ be 32 authority ++ be 32 extra)

/-- `Registration.date`: tag `keccak256("Winterlock.history.v3")`; `installedAt` is the
installing block's timestamp. -/
def dateHash (priorRoot stamp installedAt : Nat) :=
  Hk (be 32 0xec60bb6eccff9fe0720613e7b20a3c2f689f70b14f4dc69075e26e230ce1a2bd ++
    be 32 priorRoot ++ be 32 stamp ++ be 32 installedAt)

end Blanc.Lift.FlatSafeOwner.Edit
