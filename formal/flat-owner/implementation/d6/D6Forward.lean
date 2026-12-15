import FlatV.D6Slice
import FlatV.D6Call
import FlatV.D6Encode

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 2500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}
    {p : Profile} {key digest index height : Nat} {sig : Bytes}

theorem forward (fork : CoveredFork s.benvStat.fork)
    (canon : Canonical s p key digest index height sig) (dep : p.dependency < 2^160)
    (idx : index < 2^64) (bound : sig.length ≤ 32768) (len : sig.length = 1240+24*height)
    (sd : cdw s 292 < 2^128) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256)
    (ok : Good d)
    (q : SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ tag :: S)) M G) t_015b_c7 (.done (.returned d))) :
    ∃ out, StaticAnswered s b (Nat.toB256 p.dependency).toAdr
      (verifierInput (cdw s 292) index digest (sig.drop 64)) out ∧
        out.take 32 = (Nat.toB256 (cdw s 260)).toBytes := by
  simp only [args,List.cons_append,List.nil_append,canon.dependency,canon.length,canon.index,
    canon.digest] at q
  ow at q
  obtain ⟨_,_,a,q⟩ := enter (k := 17) (by decide) rfl q
  obtain ⟨_,rfl⟩ := sliced a
  ow at q
  obtain ⟨_,_,r,q⟩ := enter (k := 18) (by decide) rfl q
  onorm at r
  unfold mword at fp
  rw [fp] at r
  onorm at r
  simp only [List.set] at r
  have count : Nat.toB256 (2^256 + sig.length - 64) = Nat.toB256 (1176+24*height) := by
    rw [show 2^256 + sig.length - 64 = 2^256 + (1176+24*height) by omega,
      ← toB256_mod, Nat.add_mod_left, toB256_mod]
  simp only [Nat.reducePow] at count
  rw [count] at r
  let m := (M.read 64 32).2.write 256 (Nat.toB256 (0x1a926dff * 2^224)).toBytes
  have written : Mem.Wf m := by unfold m; mem_disch
  have free : mword m 64 = Nat.toB256 256 := by
    unfold m mword
    mem_simp
    exact fp
  have sel : (m.read 256 4).1 = toU8 (be 4 0x1a926dff) := by
    unfold m
    rw [read_write (by mem_disch),slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide)]
    decide
  obtain ⟨_,_,_,rfl,wf',fp',lo,hi,data⟩ :=
    encode written free sel sd idx (by omega : 1176+24*height ≤ 32768) r
  obtain ⟨out,answer,_,top⟩ := called fork wf' fp' lo hi ok q
  rw [data,(canon.split len).2] at answer
  exact ⟨out,answer,top⟩

end Blanc.Lift.D6Profile
