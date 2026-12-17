import FlatV.Registration
import FlatV.EditDigestHead
import FlatV.EditDigestEncoding

/-! The group update `_advance(target, k)`: the head of `groups[era()][target >> 64]`
(group 0's computed genesis head while untouched) advances by one write. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- `keccak256("Winterlock.write.v1")`. -/
def writeTag : Nat := 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff

/-- The head slot `_advance` writes: `groups[era()][dest >> 64]`. -/
def installHead (dest : Nat) (w : Nat → Nat) := headSlot (eraWord w) (dest / 2^64 % 2^64)

/-- `keccak256(abi.encode(WRITE, h.digest, h.epoch, h.writes, dest, k))`. -/
def installHash (dest : Nat) (fields : Nat → Nat) (h : HeadWords) :=
  Hk (be 32 writeTag ++ be 32 h.digest ++ be 32 h.epoch ++ be 32 h.writes ++ be 32 dest ++ fieldBytes fields)

/-- The two stored words of the advanced head, from the head `h` that `_head` returned:
the new digest, the same epoch, one more write; the upper half of the second word and
all other slots are kept. -/
structure HeadUpdate (dest : Nat) (fields : Nat → Nat) (h : HeadWords) (w v : Nat → Nat) : Prop where
  digest : v (installHead dest w) = installHash dest fields h
  epoch : v (installHead dest w + 1) % 2^64 = h.epoch
  count : v (installHead dest w + 1) / 2^64 % 2^64 = h.writes + 1
  padding : v (installHead dest w + 1) / 2^128 = w (installHead dest w + 1) / 2^128
  other : ∀ j, j%2^256 ≠ installHead dest w % 2^256 → j%2^256 ≠ (installHead dest w+1)%2^256 → v j = w j

/-- The edit's group write: digest over the target group's head (as `head()` returns it). -/
def writeHash (s : Sevm) (b : Devm) := installHash (cdw s 36) (keyWord s 68) (headOf s b (cdw s 36))
def oldEpoch (s : Sevm) (b : Devm) := (headOf s b (cdw s 36)).epoch
def newCount (s : Sevm) (b : Devm) := (headOf s b (cdw s 36)).writes + 1

abbrev Advanced (s : Sevm) (b : Devm) (v : Nat → Nat) : Prop :=
  HeadUpdate (cdw s 36) (keyWord s 68) (headOf s b (cdw s 36)) (sto b s.currentTarget) v

theorem installHead_edit (s : Sevm) (w : Nat → Nat) : installHead (cdw s 36) w = editHeadSlot s w := rfl

structure HeadAt (m : Mem) (hp digest epoch count : Nat) : Prop where
  digestWord : mword m hp = Nat.toB256 digest
  epochWord : mword m (hp+32) = Nat.toB256 epoch
  countWord : mword m (hp+64) = Nat.toB256 count

/-- `keccak256(abi.encode(_domain(), target, h))` for the advanced head `h`. -/
def contextHash (domain target digest epoch count : Nat) :=
  Hk (be 32 domain ++ be 32 target ++ be 32 digest ++ be 32 epoch ++ be 32 count)

end Blanc.Lift.FlatSafeOwner.Edit
