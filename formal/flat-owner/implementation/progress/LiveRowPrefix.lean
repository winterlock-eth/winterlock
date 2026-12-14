import FlatV.LiveRowWrite

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 3700000
variable {s : Sevm} {b : Devm} {M : Mem} {G pad n f z : Nat}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

theorem row_prefix (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+n)) (hz : z < 2^128)
    (lo : 96 ≤ M.size) (near : f ≤ M.size+32) (high : f+640 ≤ 65536)
    (aligned : M.size%32=0) (align : (f+pad)%32=0) (small : pad < 32) (len : S.length ≤ 40) (gas : 5000 ≤ G)
    (rest : ∀ (m : Mem) g, G ≤ g+5000 → m.size = max M.size (f+320+pad) → Room m (f+320) n →
      Reaches prog s (St b (Nat.toB256 (mapSlot z 3) :: Nat.toB256 64 :: Nat.toB256 32 ::
        Nat.toB256 3 :: Nat.toB256 0 :: Nat.toB256 z :: tag :: S) m g) rowTail P) :
    Reaches prog s (St b (Nat.toB256 z :: tag :: S) M G) t_0831_c74 P := by
  obtain ⟨wf,fp,low,hi⟩ := room
  have push := fork.rules_push0
  fpay 40
  fby rx_dest
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_mloadN (i' := 64) rfl rfl aligned lo fp (by wroom)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  have sz : M.size = M.size := rfl
  rowMove sz -> a atIndex 64 withSize M.size padding 0
  clear sz
  fpay 40
  fby rx_push0 push (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  rowMove a -> a1 atIndex (f+128) withSize (max M.size (f+160+pad)) padding pad
  clear a
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a1 -> a2 atIndex (f+160) withSize (max M.size (f+192+pad)) padding pad
  clear a1
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a2 -> a3 atIndex (f+192) withSize (max M.size (f+224+pad)) padding pad
  clear a2
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a3 -> a4 atIndex (f+224) withSize (max M.size (f+256+pad)) padding pad
  clear a3
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a4 -> a5 atIndex (f+256) withSize (max M.size (f+288+pad)) padding pad
  clear a4
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a5 -> a6 atIndex (f+288) withSize (max M.size (f+320+pad)) padding pad
  clear a5
  fpay 40
  fby rx_dup rfl (by rowSpace len)
  rowMove a6 -> a7 atIndex f withSize (max M.size (f+320+pad)) padding pad
  clear a6
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a7 -> a8 atIndex (f+32) withSize (max M.size (f+320+pad)) padding pad
  clear a7
  fpay 40
  fby rx_swap2
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a8 -> a9 atIndex (f+64) withSize (max M.size (f+320+pad)) padding pad
  clear a8
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_swap2
  fby rx_swap1
  fby rx_swap2
  rowMove a9 -> a10 atIndex (f+96) withSize (max M.size (f+320+pad)) padding pad
  clear a9
  fpay 40
  fby rx_pop
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_push0 push (by rowSpace len)
  fby rx_swap1
  fby rx_dup rfl (by rowSpace len)
  rowMove a10 -> a11 atIndex 0 withSize (max M.size (f+320+pad)) padding 0
  clear a10
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  rowMove a11 -> a12 atIndex 32 withSize (max M.size (f+320+pad)) padding 0
  clear a11
  fpay 55
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) rfl rfl a12 (by omega) (by omega) rfl rfl (by wroom)
  onorm at a12 ⊢
  simp only [scratch,and128] at a12 ⊢
  onorm at a12 ⊢
  refine rest _ _ (by omega) ?_ ⟨by mem_disch,?_,by omega,by omega⟩
  · exact a12
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live
