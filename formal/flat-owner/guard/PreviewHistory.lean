import FlatV.PreviewLoop

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

private theorem splitHistory (fits : 132 + cdw s 100 ≤ s.data.length)
    (pos : 0 < cdw s 100) (full : cdw s 100 % 96 = 0) (bound : cdw s 100 ≤ 24576) :
    ∃ ls, Guard.decode 256 (s.data.sliceD 132 (cdw s 100) 0) = some ls ∧
      ls.length*96 = cdw s 100 ∧
      s.data.drop 132 = Guard.encode ls ++ (s.data.drop 132).drop (cdw s 100) := by
  let bs := s.data.sliceD 132 (cdw s 100) 0
  have n : bs.length = cdw s 100 := sliceD_length ..
  have decoded : ∃ ls, Guard.decode 256 bs = some ls := by
    unfold Guard.decode
    rw [ite_eq_left (by omega)]
    exact ⟨_,rfl⟩
  obtain ⟨ls,h⟩ := decoded
  have enc := (Guard.decode_iff.mp h).1
  refine ⟨ls,h,by rw [← Guard.encode_length,← enc,n],?_⟩
  rw [← enc]
  unfold bs
  rw [List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega),List.take_append_drop]

/-- Every successful history preview on the concrete 256-link fixture
satisfies the oldest-first evidence model in the initial mapping. -/
theorem preview_history (fork : CoveredFork s.benvStat.fork)
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    Guard.preview (permissions s b) 256 (atWord s 4) (atWord s 36)
      (s.data.sliceD 132 (cdw s 100) 0) = some true := by
  obtain ⟨small,fits,nz,enabled,_,m,_,_,ok,same,left,q⟩ :=
    preview_transaction fork image fresh sel offset run yes
  obtain ⟨pos,full,bound,_,p⟩ := bounds ok small q
  obtain ⟨ls,decoded,len,bytes⟩ := splitHistory fits pos full bound
  have room : Room m 256 (ls.length*288) := ⟨left.wf,left.free,left.low,by omega⟩
  have scan := loop (i:=0) (prior:=0) fork ok ls room bytes (by omega) bound p
  rw [same] at scan
  unfold Guard.preview
  dsimp only [atWord]
  rw [ite_eq_right nz,ite_eq_left enabled,ite_eq_right (by decide : (256:Nat) ≠ 0),decoded]
  exact scan

end Blanc.Lift.FlatTransactionGuard
