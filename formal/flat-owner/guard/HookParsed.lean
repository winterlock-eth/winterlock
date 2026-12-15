import FlatV.HookCheck
import Jaune.KeccakSpec

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {nonce threshold : Nat}

/-- The guard uses EXTCODEHASH on a ByteArray. Bundle.Checked hashes
the list of the same bytes. Both implementations have the FIPS theorem. -/
private theorem pin {image : ByteArray}
    (hash : ByteArray.keccak 0 image.size image = Nat.toB256 ownerRuntime) :
    kec image.data.toList = ownerRuntime := by
  rw [ByteArray.keccak_eq_fips_of_le _ _ _ (by omega),List.drop_zero,
    List.take_of_length_le (by rw [Array.length_toList]; exact le_rfl)] at hash
  rw [kec,Bytes.keccak_eq_fips,hash,B256.toNat_toB256_of_lt (by decide)]

/-- This conclusion feeds Bundle.Parsed.finish with the actual frame
witnesses retained by the successful guard run. -/
theorem parsed (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d))
    (replies : Replies s b nonce threshold) (fixed : 65*threshold ≤ length s) :
    ∃ xs, Bundle.Parsed (bundle s) s.caller.toB256.toNat account threshold nonce ownerRuntime
      xs (ReachedRow s nonce) := by
  obtain ⟨caller,_,xs,parts,_,_,_,all⟩ := checkTransaction fork image fresh sel run replies fixed
  refine ⟨xs,caller,replies.nonceBound,parts,?_⟩
  intro x hx
  obtain ⟨split,_,_,before,⟨size,hash⟩,observed⟩ := all x hx
  exact ⟨split,before,observed,size,pin hash⟩

end Blanc.Lift.FlatTransactionGuard.Hook
