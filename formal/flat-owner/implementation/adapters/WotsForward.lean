import FlatV.WotsKey
import FlatV.WotsAnswer
import FlatV.WotsEncode

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
    {p : Profile} {key digest index height : Nat} {sig : Bytes}

/-- Slice the key off the signature, encode a canonical call to the
dependency, execute it and compare its output with the committed root. -/
theorem forward (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (canon : Canonical s p key digest index height sig) (digestBound : digest < 2^256)
    (dep : p.dependency < 2^160)
    (ok : FlatSafeOwner.d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true)
    (image : b.state.getCode (Nat.toB256 p.dependency).toAdr = WotsVerifierD6.code)
    (ordinary : s.benvStat.rules.isPrecomp (Nat.toB256 p.dependency).toAdr = false)
    (gas : 220000 ≤ G) (bound : G < 2^256)
    (size : M.size = 256) (wf : Mem.Wf M) (fp : FlatSafeOwner.mword M 64 = Nat.toB256 256) :
    Forward.Reaches prog s (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ tags)) M G) t_015b_c7 (Returned b) := by
  have v := valid canon ok
  have hi := v.height
  have ix := v.index64
  have len := v.length
  rw [canon.height] at hi
  rw [canon.index] at ix
  rw [canon.length,canon.height] at len
  let m := M.write 256 (Nat.toB256 (0x1a926dff * 2^224)).toBytes
  have written : Mem.Wf m := by unfold m; mem_disch
  have sz : m.size = 288 := by unfold m; rw [Mem.size_write_word_at,size]; rfl
  have sel : (m.read 256 4).1 = toU8 (be 4 0x1a926dff) := by
    unfold m
    rw [read_write wf,slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide)]
    decide
  let l := 1176+24*height
  let n := 4 + (192+l+FlatSafeOwner.pad l)
  have short : l ≤ 32768 := by unfold l; omega
  have last : 256+n = 452+l+FlatSafeOwner.pad l := by unfold n; omega
  let N := encoded m (cdw s 292) index digest l (s.data.sliceD 324 l 0)
  have win : Arguments.Window N (452+l+32) := allocation sz
  have lo := win.lo
  have mem : Mem.Wf N := by unfold N encoded; mem_disch
  have free : FlatSafeOwner.mword N 64 = Nat.toB256 256 := by
    unfold N encoded m FlatSafeOwner.mword
    mem_simp
    exact fp
  have wire : (N.read 256 n).1 = verifierInput (cdw s 292) index digest (sig.drop 64) := by
    rw [← (canon.split len).2]
    exact read_encoded written sel
  obtain ⟨g,paid,less,r⟩ := encode (G := G-221) (b := b) (tag := Nat.toB256 432) (md := digest)
    (S := Nat.toB256 0x1a926dff :: Nat.toB256 p.dependency :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) :: Nat.toB256 0 :: (args s ++ tags))
    fork sz v.seed ix short (by simp [args,tags]) (by omega)
  have pad : FlatSafeOwner.pad l ≤ 31 := by unfold FlatSafeOwner.pad; omega
  obtain ⟨o,good,tail⟩ := answer (G := g) fork depth canon digestBound ok image ordinary
    (by omega) (by omega) win.aligned (by omega) (by omega) (by omega) mem free wire
  refine ⟨o,good,?_⟩
  rw [last] at tail
  simp only [tags,args,List.cons_append,List.nil_append,canon.dependency,canon.length,canon.index,
    canon.digest] at r tail ⊢
  rw [show G = G-221+221 by omega]
  have shift := fork.rules_shifts
  owalk 4
  have mask : (Nat.toB256 p.dependency &&& Nat.toB256 (2^160-1)) = Nat.toB256 p.dependency := by
    rw [and_eq,Nat.mod_eq_of_lt (by omega : p.dependency < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt dep]
  refine rx_and mask (by wroom) ?_
  owalk 11
  refine rx_callRet rfl (slice (i := 64) (j := sig.length) (n := sig.length)
    fork (by omega) le_rfl (by omega) (by wroom)) ?_
  rw [show sig.length-64 = l by unfold l; omega]
  owalk 2
  refine rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := 256) (c := 6) (M' := m) rfl size rfl rfl ?_
  owalk 11
  simp only [List.set]
  exact rx_callRet rfl r tail

end Blanc.Lift.D6Profile.Live
