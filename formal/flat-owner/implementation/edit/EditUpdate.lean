import FlatV.EditDigestHead
import FlatV.EditDigestEncoding

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- The group update consumes the same six in-memory fields for an
ordinary edit and the initial manager installed by reset. -/
def fieldBytes (fields : Nat → Nat) :=
  be 32 (fields 0) ++ be 32 (fields 32) ++ be 32 (fields 64) ++
  be 32 (fields 96) ++ be 32 (fields 128) ++ be 32 (fields 160)

def installHead (dest : Nat) (w : Nat → Nat) := headSlot (w 0 % 2^64) (dest / 2^64)

def installHash (dest : Nat) (fields : Nat → Nat) (w : Nat → Nat) :=
  let k := installHead dest w
  Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++
    be 32 (w k) ++ be 32 (w (k+1) % 2^64) ++ be 32 (w (k+1) / 2^64 % 2^64) ++
    be 32 (dest) ++ fieldBytes fields)

def epochAt (dest : Nat) (w : Nat → Nat) := w (installHead dest w + 1) % 2^64
def countAt (dest : Nat) (w : Nat → Nat) := w (installHead dest w + 1) / 2^64 % 2^64 + 1

structure HeadUpdate (dest : Nat) (fields : Nat → Nat) (w v : Nat → Nat) : Prop where
  digest : v (installHead dest w) = installHash dest fields w
  epoch : v (installHead dest w + 1) % 2^64 = epochAt dest w
  count : v (installHead dest w + 1) / 2^64 % 2^64 = countAt dest w
  other : ∀ j, j%2^256 ≠ installHead dest w % 2^256 → j%2^256 ≠ (installHead dest w+1)%2^256 → v j = w j

def writeHash (s : Sevm) (w : Nat → Nat) :=
  let k := editHeadSlot s w
  Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++
    be 32 (w k) ++ be 32 (w (k+1) % 2^64) ++ be 32 (w (k+1) / 2^64 % 2^64) ++
    be 32 (cdw s 36) ++ editKeyBytes s)

def oldEpoch (s : Sevm) (w : Nat → Nat) := w (editHeadSlot s w + 1) % 2^64
def newCount (s : Sevm) (w : Nat → Nat) := w (editHeadSlot s w + 1) / 2^64 % 2^64 + 1

structure Advanced (s : Sevm) (w v : Nat → Nat) : Prop where
  digest : v (editHeadSlot s w) = writeHash s w
  epoch : v (editHeadSlot s w + 1) % 2^64 = oldEpoch s w
  count : v (editHeadSlot s w + 1) / 2^64 % 2^64 = newCount s w
  other : ∀ j, j%2^256 ≠ editHeadSlot s w % 2^256 → j%2^256 ≠ (editHeadSlot s w+1)%2^256 → v j = w j

theorem HeadUpdate.edit {s : Sevm} {w v : Nat → Nat}
    (h : HeadUpdate (cdw s 36) (keyWord s 68) w v) : Advanced s w v :=
  ⟨h.digest,h.epoch,h.count,h.other⟩

structure HeadAt (m : Mem) (hp digest epoch count : Nat) : Prop where
  digestWord : mword m hp = Nat.toB256 digest
  epochWord : mword m (hp+32) = Nat.toB256 epoch
  countWord : mword m (hp+64) = Nat.toB256 count

def factHash (role profile : Nat) :=
  Hk (be 32 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e ++
    be 32 role ++ be 32 profile)

def contextHash (domain target digest epoch count : Nat) :=
  Hk (be 32 domain ++ be 32 target ++ be 32 digest ++ be 32 epoch ++ be 32 count)

def bindHash (prior contextHashValue authority extra : Nat) :=
  Hk (be 32 0x202384909ba21247dcd5fdd05e078e71c86b7fc160060c939377e2356dd9ed02 ++
    be 32 prior ++ be 32 contextHashValue ++ be 32 authority ++ be 32 extra)

end Blanc.Lift.FlatSafeOwner.Edit
