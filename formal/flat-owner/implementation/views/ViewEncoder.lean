import FlatV.ViewPack

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256} {r : RowData}

/-- Follow the compiled nested struct encoder. The free pointer stays at
    the start of the return buffer. The end pointer is returned on the stack. -/
theorem encode (frame : RowFrame M f 288 r) (bounds : Widths r)
    (run : SFunc.Run prog s (St b (Nat.toB256 (f+320) :: Nat.toB256 f :: tag :: S) M G)
      t_2bc7_c75 (.returned d)) :
    d.stack = Nat.toB256 (f+608) :: S ∧
      (d.memory.read 64 32).1.toB256 = Nat.toB256 (f+320) ∧
      (d.memory.read (f+320) 288).1 = abiRow r := by
  have high := frame.room.high
  have wf := frame.room.wf
  have free := frame.room.free
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  have ptr := frame.ptr
  unfold mword at ptr
  simp only [List.set,ptr,read_snd,read_extend] at p
  onorm at p
  simp (disch := mem_disch) only [read_write_disj,read_extend, Nat.add_assoc, Nat.reduceAdd] at p
  obtain ⟨_,_,_,stamp,era,epoch,id,key,scope,start,height,rights⟩ := frame
  unfold mword at stamp era epoch id key scope start height rights
  simp only [id,key,scope,start,height,rights] at p
  onorm at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_write_disj,read_extend, read_snd, Nat.add_assoc,Nat.reduceAdd, stamp,era,epoch] at eq
  onorm at eq
  obtain ⟨_,_,_,_,_,_⟩ := bounds
  simp (disch := omega) only [List.set,Nat.mod_eq_of_lt] at eq
  cases eq
  refine ⟨rfl,?_,?_⟩
  · rw [St.memory]
    mem_simp
    exact free
  rw [St.memory,read_288]
  simp (disch := mem_disch) only [read_write_disj,read_write_word,read_extend, Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,List.append_assoc,abiRow]

end Blanc.Lift.FlatSafeOwner.Views
