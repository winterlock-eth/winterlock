import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (Room mword)
set_option autoImplicit false
set_option maxHeartbeats 2200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G pk : Nat}

private theorem packed (wf : Mem.Wf M) (x y z w : B256) :
    (((((M.write (f+32) x.toBytes).write (f+42) y.toBytes).write (f+62) z.toBytes).write
      (f+77) w.toBytes).read (f+32) 77).1 =
      x.toBytes.take 10 ++ (y.toBytes.take 20 ++ (z.toBytes.take 15 ++ w.toBytes)) := by
  have rd := Blanc.Lift.Mem.reads_data M
  have wf1 := wf.write (f+32) x.toBytes
  have wf2 := wf1.write (f+42) y.toBytes
  have wf3 := wf2.write (f+62) z.toBytes
  have rd' := (((rd.write wf (f+32) x.toBytes).write wf1 (f+42) y.toBytes).write wf2 (f+62)
    z.toBytes).write wf3 (f+77) w.toBytes
  rw [rd'.read,show (77 : Nat) = 10 + (20 + (15 + 32)) from rfl, slice_split,
    slice_write_before _ _ (by omega),slice_write_before _ _ (by omega),
    slice_write_before _ _ (by omega),
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide),
    slice_split _ _ 20 (15 + 32),show f+32+10=f+42 from rfl,
    slice_write_before _ _ (by omega),slice_write_before _ _ (by omega),
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide),
    slice_split _ _ 15 32,show f+42+20=f+62 from rfl,
    slice_write_before _ _ (by omega),
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; decide),
    show f+62+15=f+77 from rfl,
    slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]),
    List.take_of_length_le (l := w.toBytes) (by rw [B256.length_toBytes])]

/-- From the return address of `_announce`: the constructor returns the
45-byte proxy for the pinned implementation followed by the key. -/
theorem proxy_return (room : Room M f 200)
    (p : SFunc.RunCut prog s [] (St b [Nat.toB256 pk, FlatProxy.implementation] M G)
      t_014f_c12 (.done (.halted d))) :
    d.getStor = b.getStor ∧ d.logs = b.logs ∧ d.output = (FlatProxy.runtime (Nat.toB256 pk)).toList := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,eq,out,stor,logs⟩ := ric_return p
  cases eq
  refine ⟨funext stor,logs,?_⟩
  onorm at out
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at out
  onorm at out
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at out
  onorm at out
  have length : Nat.toB256 (2^256 + (2^256 + (109+f) - f) % 2^256 - 32) = Nat.toB256 77 := by
    rw [show 2^256 + (2^256 + (109+f) - f) % 2^256 - 32 = 2^256+77 by omega,← toB256_mod]
    rfl
  simp only [Nat.reducePow] at length
  simp (disch := mem_disch) only [length,read_write_disj,read_write_word,
    toB256_toU8_be,toNat_toB256',Nat.reducePow,Nat.reduceMod,read_extend] at out
  rw [out,packed (by mem_disch),ByteArray.toList_eq_toList_data,FlatProxy.runtime_bytes,
    show ∀ (A B C P : List UInt8), A ++ (B ++ (C ++ P)) = (A ++ (B ++ C)) ++ P by
      intros; simp only [List.append_assoc]]
  congr 1

end Blanc.Lift.Init.Member
