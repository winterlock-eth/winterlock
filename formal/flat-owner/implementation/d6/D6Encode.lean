import FlatV.D6Lift
import FlatV.D6Verifier
import FlatV.AbiArgs

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {b d : Devm} {M : Mem} {G seed index digest len : Nat}
    {tag : B256} {S : List B256}

private def encoded (M : Mem) (seed index digest len : Nat) (proof : Bytes) : Mem :=
  (((((((M.write 260 (Nat.toB256 0x1af00000418).toBytes).write
    292 (Nat.toB256 seed).toBytes).write 324 (Nat.toB256 index).toBytes).write
    356 (Nat.toB256 digest).toBytes).write 388 (Nat.toB256 160).toBytes).write
    420 (Nat.toB256 len).toBytes).write 452 proof).write (452+len) (Nat.toB256 0).toBytes

private theorem read_encoded (wf : Mem.Wf M)
    (sel : (M.read 256 4).1 = toU8 (be 4 0x1a926dff)) :
    ((encoded M seed index digest len (s.data.sliceD 324 len 0)).read 256
      (4 + (192+len+pad len))).1 = verifierInput seed index digest (s.data.sliceD 324 len 0) := by
  rw [read_split, read_split _ _ (192+len) (pad len),read_split _ _ 192 len,read_192]
  unfold encoded verifierInput
  simp (disch := mem_disch) only [Nat.reduceAdd,read_pad,read_write_word,read_write_self,
    read_write_disj,toU8_append,List.append_assoc,sel,sliceD_length,
    show 260 + (192+len) = 452+len by omega]
  rfl

theorem encode (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 256)
    (sel : (M.read 256 4).1 = toU8 (be 4 0x1a926dff))
    (sd : seed < 2^128) (idx : index < 2^64) (bound : len ≤ 32768)
    (run : SFunc.Run prog s (St b (Nat.toB256 260 :: Nat.toB256 len :: Nat.toB256 324 ::
      Nat.toB256 digest :: Nat.toB256 index :: Nat.toB256 seed :: Nat.toB256 0x1af00000418 ::
      tag :: S) M G) t_043b_c18 (.returned d)) :
    ∃ m gas last, d = St b (Nat.toB256 last :: S) m gas ∧ Mem.Wf m ∧
      mword m 64 = Nat.toB256 256 ∧ 256 ≤ last ∧ last < 2^256 ∧
      (m.read 256 (last-256)).1 = verifierInput seed index digest (s.data.sliceD 324 len 0) := by
  have q := run.cut
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  onorm at eq
  have aligned : (2^256-32) &&& (len+31) = len + pad len := by
    rw [show 2^256-32 = (2^251-1)*2^5 by decide, Nat.and_comm, and_mask]
    unfold pad
    omega
  simp only [Nat.reducePow,Nat.reduceSub] at aligned
  simp only [List.set, and128, Nat.mod_eq_of_lt sd, aligned,
    show 192 + (len+260) = 452+len by omega] at eq
  cases eq
  refine ⟨encoded M seed index digest len (s.data.sliceD 324 len 0),_,
    len+pad len+260+192,rfl,?_,?_,by omega,by unfold pad; omega,?_⟩
  · unfold encoded; mem_disch
  · unfold encoded mword
    mem_simp
    exact fp
  rw [show len+pad len+260+192-256 = 4+(192+len+pad len) by omega]
  exact read_encoded wf sel

end Blanc.Lift.D6Profile
