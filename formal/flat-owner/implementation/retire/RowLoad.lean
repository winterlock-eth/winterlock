import FlatV.RowMemory

/-! Follow the initial empty allocation, mapping lookup, five storage words and the deletion path. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem rowBegin {z f n : Nat} (room : Room M f (320+n)) (hz : z < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74 (.returned d)) :
    ∃ m gas, Room m (f+320) n ∧ Keeps M m f ∧ SFunc.RunCut prog s [] (St b (Nat.toB256 (mapSlot z 3) ::
      Nat.toB256 64 :: Nat.toB256 32 :: Nat.toB256 3 :: Nat.toB256 0 :: Nat.toB256 z :: tag :: S) m gas)
      rowTail (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  onorm at p
  simp only [scratch, and128, List.set, fp] at p
  onorm at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp

def changedEra (w : Nat → Nat) (k : Nat) :=
  Nat.toB256 (if ¬w 0 % 2^64 = (rowData w k).era then 1 else 0)

theorem loadRow {z f k n : Nat} (room : Room M f (320+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 k ::
      Nat.toB256 64 :: Nat.toB256 32 :: Nat.toB256 3 :: Nat.toB256 0 :: Nat.toB256 z :: tag :: S) M G)
      rowTail (.done (.returned d))) :
    let w := sto b s.currentTarget
    let x := changedEra w k
    ∃ after m gas, after.getStor = b.getStor ∧ RowFrame m f n (rowData w k) ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St after (Nat.toB256 2516 :: x :: x :: Nat.toB256 f :: Nat.toB256 z :: tag :: S)
        m gas) (.branchTo t_099a_c74 7) (.done (.returned d)) := by
  have wf := room.wf
  have fp := room.free
  have lo := room.low
  have hi := room.high
  have hS := fork.shanghaiOnwards
  have p := run
  ow at p
  onorm at p
  simp only [fp, mask64, mask8, List.set] at p
  onorm at p
  have m8 (a : Nat) : a % 2^256 % 256 = a % 256 := by omega
  have m64 (a : Nat) : a % 2^256 % 2^64 = a % 2^64 := by omega
  simp only [Nat.reducePow] at m8 m64
  simp only [m8,m64,Nat.add_comm 4 k] at p
  refine ⟨_,_,_,?_,row_frame room _,?_,p⟩
  · funext a
    simp only [afterSload_getStor]
  exact rowMem_keeps wf _

theorem clearRow {old z : B256} {f n : Nat} (room : Room M f (320+n))
    (p : SFunc.RunCut prog s [] (St b (old :: z :: tag :: S) M G) t_09da_c7 (.done (.returned d))) :
    ∃ gas, d = St b (Nat.toB256 f :: S) (rowMem M f blank) gas := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp only [fp, List.set] at eq
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

end Blanc.Lift.FlatSafeOwner
