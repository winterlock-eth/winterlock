import FlatV.WotsJumps
import FlatV.WotsDecode
import FlatV.WotsBounds
import FlatV.WotsCommit
import FlatV.WotsForward

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {p : Profile} {key md index height : Nat} {sig : Bytes}

theorem shape
    (ok : FlatSafeOwner.d6Verify p.parameters key md index height (sig.map UInt8.toNat) = true) :
    p.parameters = 0 ∧ height ≤ 64 ∧ index < 2^64 ∧ sig.length ≤ 32768 := by
  simp only [FlatSafeOwner.d6Verify,toU8_map,decide_eq_true_eq] at ok
  obtain ⟨pa,_,hi,limit,len,_⟩ := ok
  exact ⟨pa,hi,Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by decide : 0 < 2) hi),by omega⟩

/-- Execute the adapter from PC zero at the owner's gas grant. The
verification cost depends on height and the dependency may be cold. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (gas : b.gasLeft = 3000000) (depth : s.depth ≠ 0)
    (dep : p.dependency < 2^160) (keyBound : key < 2^256) (mdBound : md < 2^256)
    (data : s.data = FlatSafeOwner.adapterInputAt p key md index height sig)
    (verifier : b.state.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (ok : FlatSafeOwner.d6Verify p.parameters key md index height (sig.map UInt8.toNat) = true) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = toU8 (be 32 1) ∧
      post.error = b.error := by
  obtain ⟨pa,ht,ix,len⟩ := shape ok
  have c := canonical dep (by rw [pa]; decide) keyBound mdBound ix (by omega) len data
  have v := valid c ok
  have hi : s.data.length < 2^64 := by
    rw [data]
    simp only [FlatSafeOwner.adapterInputAt,toU8_length,List.length_append,be_length,
      List.length_replicate]
    omega
  obtain ⟨_,⟨d,m,g,err,lo,al,wf,fp,rfl⟩,r⟩ :=
    bindKey (G := 2998388) (b := b) (S := tags) (P := Returned b) fork v (by decide)
      (fun _ => forward fork depth c mdBound dep ok verifier ordinary (by decide) (by decide))
  have body := bounds fork v (by decide) (read fork v (by decide) r)
  obtain ⟨post,done,out,clean⟩ := finish (s := s) (b := d)
    (tag := Nat.toB256 0x4cb63b89) (G := g) lo al wf fp
  have full := dispatch fork value hi c dep ix ht body done
  rw [show 2998388+262+350+339+661 = b.gasLeft from gas.symm,← St.self fresh.1 fresh.2] at full
  exact ⟨post,lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩,
    out,clean.trans err⟩

end Blanc.Lift.D6Profile.Live
