import FlatV.WotsRuns
import FlatV.D6Model
import FlatV.BuildWalk

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {S : List B256} {G n : Nat}
    {p : Profile} {key digest index height : Nat} {sig : Bytes}

structure Valid (s : Sevm) : Prop where
  params : cdw s 36 = 0
  positive : 0 < cdw s 164
  height : cdw s 164 ≤ 64
  limit : cdw s 132 < 2^(cdw s 164)
  length : cdw s 228 = 1240 + 24*cdw s 164
  nonzero : cdw s 260 ≠ 0
  aligned : cdw s 260 % 2^64 = 0
  seed : cdw s 292 < 2^128
  key : cdw s 68 = keyOf (cdw s 260) (cdw s 292)
  root : Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 (cdw s 292)
    (cdw s 132) (cdw s 100) (s.data.sliceD 324 (1176+24*cdw s 164) 0) = .word (cdw s 260)

theorem valid (canon : Canonical s p key digest index height sig)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true) :
    Valid s := by
  simp only [FlatSafeOwner.d6Verify,toU8_map,decide_eq_true_eq] at ok
  obtain ⟨pa,lo,hi,limit,len,nz,align,sd,ke,root⟩ := ok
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
    Nat.mod_eq_of_lt (cdw_lt ..)] at nz align sd ke root
  refine ⟨canon.parameters.trans pa,by rwa [canon.height],by rwa [canon.height],
    by rwa [canon.index,canon.height],by rwa [canon.length,canon.height],nz,align,sd,
    canon.material.trans ke,?_⟩
  rw [canon.index,canon.digest,canon.height,(canon.split len).2]
  exact root

theorem Valid.index64 (v : Valid s) : cdw s 132 < 2^64 :=
  Nat.lt_of_lt_of_le v.limit (Nat.pow_le_pow_right (by decide : 0 < 2) v.height)

/-- Read the two leading proof words from canonical calldata. The very
same root and seed occur in the reference computation. -/
theorem valid_runs (fork : CoveredFork s.benvStat.fork)
    (canon : Canonical s p key digest index height sig)
    (digestBound : digest < 2^256)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true) :
    height ≤ 64 ∧ Runs s WotsVerifierD6.code
      (verifierInput (cdw s 292) index digest (sig.drop 64))
      (toU8 (be 32 (cdw s 260))) (49843 + 261*height) := by
  have v := valid canon ok
  have hi := v.height
  have idx := v.index64
  have len := v.length
  have root := v.root
  rw [canon.height] at hi
  rw [canon.index] at idx
  rw [canon.length,canon.height] at len
  rw [canon.index,canon.digest,canon.height,(canon.split len).2] at root
  exact ⟨hi,verifier_runs fork v.seed idx digestBound hi (by rw [List.length_drop]; omega) root⟩

/-- At PC 0x1b0 the encoded input starts at the free pointer. Execute
through GAS, STATICCALL and the success branch at the pinned D6 adapter.
The continuation receives the actual returned root and updated memory. -/
theorem call {P : Outcome → Prop} {tag : B256}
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
      Forward.Reaches prog s (St d (0 :: Nat.toB256 (256+n) :: tag ::
        Nat.toB256 p.dependency :: S)
        ((M.extends [(256,n),(256,32)]).write 256 (toU8 (be 32 (cdw s 260)))) (d.gasLeft-22))
          t_01cb_c7 P) :
    Forward.Reaches prog s (St b (Nat.toB256 (256+n) :: tag :: Nat.toB256 p.dependency :: S)
      M (G+27)) t_01b0_c7 P := by
  obtain ⟨hi,run⟩ := valid_runs fork canon digestBound ok
  have size : (Nat.toB256 n).toNat = n := B256.toNat_toB256_of_lt (by omega)
  obtain ⟨d,step,post,err,left,enough⟩ :=
    verifier_child (S := Nat.toB256 (256+n) :: tag :: Nat.toB256 p.dependency :: S)
      (ii := Nat.toB256 256) (is := Nat.toB256 n) (oi := Nat.toB256 256) (os := Nat.toB256 32)
      (M := M) (t := Nat.toB256 p.dependency) (b := b) (V := 49843 + 261*height)
      fork depth (by wroom) gas bound (by omega) aligned (by rw [size]; exact inside) outside
      (by rw [size]; exact wire) image (by decide +kernel) ordinary run
  obtain ⟨o,good,h⟩ := tail d post.returnData err left enough
  refine ⟨o,good,?_⟩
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
  exact h

end Blanc.Lift.D6Profile
