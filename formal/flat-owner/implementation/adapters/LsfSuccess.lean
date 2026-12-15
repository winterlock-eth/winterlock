import FlatV.LsfCall
import FlatV.LsfDecode
import FlatV.LsfJumps

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {p : Profile} {key md : Nat} {sig : Bytes}

/-- The 3,000,000 gas supplied by FlatSafeOwner more than covers the
adapter and the successful child, even for a cold dependency. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (gas : b.gasLeft = 3000000) (depth : s.depth ≠ 0)
    (dep : p.dependency < 2^160) (params : p.parameters = 0)
    (keyBound : key < 2^256) (mdBound : md < 2^256)
    (data : s.data = FlatSafeOwner.adapterInput p key md sig)
    (verifier : b.state.getCode (Nat.toB256 p.dependency).toAdr = LeanSphincsFVerifier.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (ok : LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 md) (sig.map UInt8.toNat) = true) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 1) ∧
      post.error = b.error ∧ post.gasLeft = 2901550 -
        accessCost (Nat.toB256 p.dependency).toAdr b.accessedAddresses := by
  have len := lsf_length ok
  have c := D6Profile.canonical (s := s) (index := 0) (height := 0) (sig := sig)
    dep (by rw [params]; decide) keyBound mdBound (by decide) (by decide) (by omega) data
  have size : s.data.length = 4932 := by
    rw [data]
    simp only [FlatSafeOwner.adapterInput,toU8_length,List.length_append,be_length,
      len,List.length_replicate]
  have bytes := (packed_input startRoom.wf c.span (c.length.trans len)).2
  rw [data,FlatSafeOwner.adapter_packed _ _ _ (by omega)] at bytes
  obtain ⟨post,run,out,clean,cost⟩ :=
    verified (b := b) (G := 2998310) fork depth (by decide) (by decide)
      (c.parameters.trans params) c.index c.height (c.length.trans len)
      (by rw [c.dependency]; exact verifier) (by rw [c.dependency]; exact ordinary)
      (by rw [bytes]; exact lsf_runs fork ok)
  have full := dispatch fork value size c dep len run
  rw [show 2998310+1015+675 = b.gasLeft from gas.symm,← St.self fresh.1 fresh.2] at full
  refine ⟨post,lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩,
    out,clean,?_⟩
  rw [cost,c.dependency]
  omega

end Blanc.Lift.LeanSphincsProfile
