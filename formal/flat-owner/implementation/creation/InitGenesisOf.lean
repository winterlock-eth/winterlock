import FlatV.InitInvariant
import FlatV.LiveRowAt

/-! The created member at later calls. The runtime reads the genesis key back
from the member's own code (`_genesisMaterial()`: EXTCODESIZE, then
EXTCODECOPY of the 32 bytes after offset 45). For the 77 bytes the constructor
deposited, that read is the key. So every later call on the same member and
chain meets `GenesisOf` for creation's codec, and both fields of
`GenesisHashes`: the bootstrap fact is a closed constant, and row 0's stamp is
the stamp the successful creation checked. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- `_genesisMaterial()` on the proxy followed by a key returns the key: the
code is 77 bytes long and bytes 45 to 76 are the key, most significant first. -/
theorem genesisMaterial_runtime {s : Sevm} {b : Devm} {key : B256}
    (code : selfCode s b = FlatProxy.runtime key) : genesisMaterial s b = key.toNat := by
  have bytes : (FlatProxy.runtime key).toList = FlatProxy.proxy.data.toList ++ key.toBytes := by
    rw [ByteArray.toList_eq_toList_data, FlatProxy.runtime_bytes]
  have plen : FlatProxy.proxy.data.toList.length = 45 := by decide +kernel
  have klen : key.toBytes.length = 32 := rfl
  have size : (FlatProxy.runtime key).size % 2^256 = 77 := by
    rw [ByteArray.size_eq_length_toList, bytes, List.length_append, plen, klen]
    decide
  unfold genesisMaterial
  rw [code, ite_eq_left size, ByteArray.sliceD_eq, bytes, List.sliceD, List.drop_left' plen,
    List.takeD_of_length_le _ key.toBytes 32 klen.le, klen, Nat.sub_self, List.replicate_zero, List.append_nil,
    B256.toB256_toBytes]

end Blanc.Lift.FlatSafeOwner

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (GenesisOf selfCode genesisMaterial genesisMaterial_runtime
  genesisStampOf genesisContextOf genesisPlanOf genesisHeadOf)
open _root_.Blanc.Lift.FlatSafeOwner.Live (GenesisHashes)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
variable {s t : Sevm} {b : Devm} {msg : Msg} {post : Devm} {pk : Nat}

/-- The key word in an encoding is the key modulo 2^256. -/
theorem key_word (pk : Nat) : be 32 (keyOf pk) = be 32 pk := by
  simp only [keyOf]
  rw [B256.toNat_toB256, Nat.lo_eq, show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num, be_mod]

/-- The bootstrap fact `Registration.fact(Bootstrap, LEAN_SPHINCS_F)` is nonzero: the
kernel computes the Keccak hash, as for `fact_ne` in construction/BuildHash.lean. That
module cannot be imported next to `GenesisHashes` (progress/LiveRowAt.lean): both
folders define `Forward.Reaches.jump`. -/
theorem fact_nonzero : factHash 0 lsfId ≠ 0 := by
  decide +kernel

/-- Two frames with the same signing domain have the same owner and chain. -/
theorem domain_parts (same : FlatSafeOwner.domain s = FlatSafeOwner.domain t) :
    ownerOf s = ownerOf t ∧ chainOf s = chainOf t :=
  Agile.Domain.mk.inj same

/-- Row 0's stamp as the runtime computes it (`genesisStampOf`, for the key the
code carries) is the stamp the constructor computed (`stampWord`), at any
frame with the creation frame's domain. -/
theorem genesisStamp_eq (same : FlatSafeOwner.domain s = FlatSafeOwner.domain t) :
    genesisStampOf s (keyOf pk) = stampWord t pk := by
  obtain ⟨owner, chain⟩ := domain_parts same
  have plan : genesisPlanOf (keyOf pk) = planWord 1 0 lsfId pk := by
    unfold genesisPlanOf planWord
    rw [key_word]
  have head : genesisHeadOf (keyOf pk) = headWord pk := by
    unfold genesisHeadOf headWord writeBytes writeTag
    rw [key_word]
  unfold genesisStampOf genesisContextOf FlatSafeOwner.contextWord stampWord contextWord
    FlatSafeOwner.domainWord domainWord
  rw [plan, head, owner, chain]

/-- The member's code read at a later call: the key it was created with. -/
theorem Installed.key (h : Installed msg post pk)
    (same : FlatSafeOwner.domain s = FlatSafeOwner.domain (frame msg))
    (code : b.getCode msg.currentTarget = post.getCode msg.currentTarget) :
    genesisMaterial s b = keyOf pk := by
  have self : selfCode s b = FlatProxy.runtime (Nat.toB256 pk) := by
    unfold selfCode
    rw [(domain_parts same).1]
    unfold ownerOf
    rw [toB256_toNat, toAdr_toB256]
    exact code.trans h.runtime
  exact genesisMaterial_runtime self

/-- `GenesisOf` at every later call on a created member: in a frame with the
creation frame's domain (same member address and chain) and a state where the
member's code is still what the creation deposited, the runtime's genesis
reads match creation's codec, whatever the group heads. -/
theorem Installed.genesisOf {head : Nat → Local.Group → Nat} (h : Installed msg post pk)
    (same : FlatSafeOwner.domain s = FlatSafeOwner.domain (frame msg))
    (code : b.getCode msg.currentTarget = post.getCode msg.currentTarget) :
    GenesisOf s b (codec (frame msg) pk head) where
  key := h.key same code
  stamp := genesisStamp_eq (pk := pk) same
  plan := by
    have row : rowId ⟨0, 0⟩ = 0 := by simp only [rowId, Nat.zero_mul, Nat.add_zero]
    show planWord 1 (rowId ⟨0, 0⟩) genesisId (keyOf pk) = genesisPlanOf (keyOf pk)
    rw [row]
    unfold planWord genesisPlanOf genesisId
    rfl
  nonzero := by
    intro z
    have back : Nat.toB256 pk = Nat.toB256 (Nat.toB256 pk).toNat := (toB256_toNat _).symm
    rw [show (Nat.toB256 pk).toNat = 0 from z] at back
    exact h.material (back.trans (by decide))

/-- Both `require(result != 0)` checks of the computed genesis row 0 hold at
every later call on a created member: the bootstrap fact is a nonzero
constant (`fact_nonzero`), and row 0's stamp is the one the creation checked
(`Installed.root`). The genesis row's dated root, which includes the
creation time, stays a premise (`HistoryHashes.date`). -/
theorem Installed.genesisHashes (h : Installed msg post pk)
    (same : FlatSafeOwner.domain s = FlatSafeOwner.domain (frame msg))
    (code : b.getCode msg.currentTarget = post.getCode msg.currentTarget) : GenesisHashes s b where
  fact := fact_nonzero
  stamp := by
    rw [h.key same code, genesisStamp_eq same]
    exact h.root

end Blanc.Lift.Init.Member
