import FlatV.WotsRuns
import FlatV.D6Model

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {S : List B256} {G n : Nat}
    {p : Profile} {key digest index height : Nat} {sig : Bytes}

/-- Read the two leading proof words from canonical calldata. The very
same root and seed occur in the reference computation. -/
theorem valid_runs (fork : CoveredFork s.benvStat.fork)
    (canon : Canonical s p key digest index height sig)
    (digestBound : digest < 2^256)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true) :
    height ≤ 64 ∧ Runs s WotsVerifierD6.code
      (verifierInput (cdw s 292) index digest (sig.drop 64))
      (toU8 (be 32 (cdw s 260))) (49843 + 261*height) := by
  simp only [FlatSafeOwner.d6Verify,toU8_map,decide_eq_true_eq] at ok
  obtain ⟨_,_,hi,limit,len,_,_,sd,_,root⟩ := ok
  have words := (canon.split len).1
  rw [toU8_append,List.append_assoc] at words
  have size (a : Nat) : (toU8 (be 32 a)).length = 32 := by rw [toU8_length,be_length]
  have first := congrArg (List.take 32) words
  rw [List.take_left' (size _)] at first
  have rest := congrArg (List.drop 32) words
  rw [List.drop_left' (size _)] at rest
  have second := congrArg (List.take 32) rest
  rw [List.take_left' (size _)] at second
  simp only [first,second,toB256_toU8_be,OwnerEvm.toNat_toB256',
    Nat.mod_eq_of_lt (cdw_lt ..)] at sd root
  have idx := Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  exact ⟨hi,verifier_runs fork sd idx digestBound hi (by rw [List.length_drop]; omega) root⟩

/-- At PC 0x1b0 the encoded input starts at the free pointer. Execute
through GAS, STATICCALL and the success branch at the pinned D6 adapter.
The continuation receives the actual returned root and updated memory. -/
theorem call {o : Outcome} {tag : B256}
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (canon : Canonical s p key digest index height sig) (digestBound : digest < 2^256)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true)
    (image : b.state.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (gas : 200000 ≤ G) (bound : G < 2^256) (room : S.length ≤ 30)
    (aligned : M.size % 32 = 0) (inside : 256+n ≤ M.size) (outside : 288 ≤ M.size)
    (count : 256+n < 2^256) (free : FlatSafeOwner.mword M 64 = Nat.toB256 256)
    (wire : (M.read 256 n).1 = verifierInput (cdw s 292) index digest (sig.drop 64))
    (tail : ∀ d : Devm, d.returnData = toU8 (be 32 (cdw s 260)) → d.error = b.error →
      d.gasLeft = G - accessCost (Nat.toB256 p.dependency).toAdr b.accessedAddresses -
        (49843 + 261*height) → 97000 ≤ d.gasLeft →
      SFunc.RunExact prog s (St d (0 :: Nat.toB256 (256+n) :: tag ::
        Nat.toB256 p.dependency :: S)
        ((M.extends [(256,n),(256,32)]).write 256 (toU8 (be 32 (cdw s 260)))) (d.gasLeft-22))
          t_01cb_c7 o) :
    SFunc.RunExact prog s (St b (Nat.toB256 (256+n) :: tag :: Nat.toB256 p.dependency :: S)
      M (G+27)) t_01b0_c7 o := by
  obtain ⟨hi,run⟩ := valid_runs fork canon digestBound ok
  have size : (Nat.toB256 n).toNat = n := B256.toNat_toB256_of_lt (by omega)
  obtain ⟨d,step,post,err,left,enough⟩ :=
    verifier_child (S := Nat.toB256 (256+n) :: tag :: Nat.toB256 p.dependency :: S)
      (ii := Nat.toB256 256) (is := Nat.toB256 n) (oi := Nat.toB256 256) (os := Nat.toB256 32)
      (M := M) (t := Nat.toB256 p.dependency) (b := b) (V := 49843 + 261*height)
      fork depth (by wroom) gas bound (by omega) aligned (by rw [size]; exact inside) outside
      (by rw [size]; exact wire) image (by decide +kernel) ordinary run
  owalk 3
  refine rx_mloadN (i' := 64) rfl rfl aligned (by omega) free (by wroom) ?_
  owalk 3
  have sub : Nat.toB256 (256+n) - Nat.toB256 256 = Nat.toB256 n := by
    apply B256.toNat_inj
    rw [sub_eq,OwnerEvm.toNat_toB256',size,Nat.mod_eq_of_lt count]
    omega
  rw [sub]
  owalk 3
  refine rx_staticcall_at fork step post ?_
  rw [size,show (Bytes.toB256 [32]).toNat = 32 from rfl,
    List.take_of_length_le (by rw [toU8_length,be_length]),
    show d.gasLeft = d.gasLeft-22+22 by omega]
  owalk 4
  refine rx_bs (by decide) ?_
  exact tail d post.returnData err left enough

end Blanc.Lift.D6Profile
