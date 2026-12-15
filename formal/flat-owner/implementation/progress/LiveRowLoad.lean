import FlatV.RetireCalls
import FlatV.LiveRowEpoch
import FlatV.LiveRowWrite

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {s : Sevm} {b : Devm} {M : Mem} {G pad start n f z k : Nat}
    {tag : B256} {S : List B256}

theorem row_until_test {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+n))
    (near : f ≤ M.size) (high : f+320 ≤ 81920) (aligned : M.size%32=0) (align : (f+pad)%32=0) (small : pad < 32)
    (len : S.length ≤ 40) (gas : 25000 ≤ G) (spent : start ≤ G+5000)
    (tail : ∀ (u : Devm) (m : Mem) (g : Nat) (dst flag : B256), u.state = b.state →
      m.size = max M.size (f+320+pad) → Room m (f+320) 0 →
      mword m (f+96) = Nat.toB256 (rowData (sto b s.currentTarget) k).epoch →
      5100 ≤ g → start ≤ g+24900 →
      (sto b s.currentTarget 0 % 2^64 = (rowData (sto b s.currentTarget) k).era → flag = 0) →
      Reaches prog s (St u (dst :: flag :: flag :: Nat.toB256 f :: Nat.toB256 z :: tag :: S) m g)
        (.branchTo t_099a_c74 7) P) :
    Reaches prog s (St b (Nat.toB256 k :: Nat.toB256 64 :: Nat.toB256 32 ::
        Nat.toB256 3 :: Nat.toB256 0 :: Nat.toB256 z :: tag :: S) M G)
      rowTail P := by
  obtain ⟨wf,fp,low,hi⟩ := room
  have shift := fork.rules_shifts
  have sz : M.size = M.size := rfl
  fpay 40
  fby rx_dup rfl (by rowSpace len)
  fby rx_mloadN (i' := 64) rfl rfl aligned (by omega) fp (by wroom)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  rowMove sz -> a atIndex 64 withSize M.size padding 0
  clear sz
  fpay 10
  fby rx_dup rfl (by rowSpace len)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_swap1
  fby rx_dup rfl (by rowSpace len)
  rowMove a -> a1 atIndex (f+128) withSize (max M.size (f+160+pad)) padding pad
  clear a
  fpay 15
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a1 -> a2 atIndex (f+160) withSize (max M.size (f+192+pad)) padding pad
  clear a1
  fpay 15
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a2 -> a3 atIndex (f+192) withSize (max M.size (f+224+pad)) padding pad
  clear a2
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_div rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a3 -> a4 atIndex (f+224) withSize (max M.size (f+256+pad)) padding pad
  clear a3
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_div rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a4 -> a5 atIndex (f+256) withSize (max M.size (f+288+pad)) padding pad
  clear a4
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_swap1
  fby row_swap3
  fby rx_div rfl (by rowSpace len)
  fby rx_swap1
  fby rx_swap2
  fby rx_and rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a5 -> a6 atIndex (f+288) withSize (max M.size (f+320+pad)) padding pad
  clear a5
  fpay 40
  fby rx_swap1
  fby rx_dup rfl (by rowSpace len)
  rowMove a6 -> a7 atIndex f withSize (max M.size (f+320+pad)) padding pad
  clear a6
  fpay 15
  fby row_swap5
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby row_swap4
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby row_swap4
  fby rx_swap1
  fby row_swap4
  rowMove a7 -> a8 atIndex (f+32) withSize (max M.size (f+320+pad)) padding pad
  clear a7
  fpay 15
  fby rx_push rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby rx_dup rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_swap2
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_swap1
  rowMove a8 -> a9 atIndex (f+64) withSize (max M.size (f+320+pad)) padding pad
  clear a8
  fpay 40
  fby rx_push rfl (by rowSpace len)
  fby rx_swap1
  fby rx_div rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_and rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_add (by rowSpace len)
  rowMove a9 -> a10 atIndex (f+96) withSize (max M.size (f+320+pad)) padding pad
  clear a9
  fpay 15
  fby row_swap3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fby rx_swap1
  fby row_swap3
  fby rx_swap2
  fby rx_and rfl (by rowSpace len)
  fby rx_eq rfl (by rowSpace len)
  fby rx_iszero rfl (by rowSpace len)
  fby rx_dup rfl (by rowSpace len)
  fby rx_push rfl (by rowSpace len)
  have m8 (a : Nat) : a % 2^256 % 256 = a % 256 := by omega
  have m64 (a : Nat) : a % 2^256 % 2^64 = a % 2^64 := by omega
  simp only [Nat.reducePow] at m8 m64
  onorm at a10 ⊢
  simp only [mask64,mask8] at a10 ⊢
  onorm at a10 ⊢
  simp only [m8,m64,Nat.add_comm 4 k] at a10 ⊢
  refine tail _ _ _ _ _ ?_ a10 ?_ ?_ (by omega) (by omega) ?_
  · simp only [row_state]
  · refine ⟨by mem_disch,?_,by omega,by omega⟩
    mem_simp
  · unfold mword
    mem_simp
    rfl
  · intro era
    simp only [rowData,Nat.reducePow] at era
    rw [era]
    onorm

theorem row_load (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+n)) (hz : z < 2^128)
    (era : sto b s.currentTarget 0 % 2^64 = (rowData (sto b s.currentTarget) k).era)
    (epoch : rowHead (sto b s.currentTarget) z = (rowData (sto b s.currentTarget) k).epoch)
    (near : f ≤ M.size) (high : f+320 ≤ 81920) (aligned : M.size%32=0) (align : (f+pad)%32=0) (small : pad < 32)
    (len : S.length ≤ 40) (gas : 25000 ≤ G) (spent : start ≤ G+5000) :
    Reaches prog s (St b (Nat.toB256 k :: Nat.toB256 64 :: Nat.toB256 32 ::
        Nat.toB256 3 :: Nat.toB256 0 :: Nat.toB256 z :: tag :: S) M G)
      rowTail (RowOut b start (max M.size (f+320+pad)) f S) := by
  refine row_until_test (pad := pad) (start := start) fork room near high aligned align small len gas spent ?_
  intro u m g dst flag st sz sp ep left cost passed
  have low := room.low
  fpay 80
  fby rx_btz (passed era)
  refine row_compare fork sz (by omega) low (by omega) high sp.wf ep hz ?_ sp.free st len (by omega) (by omega)
  have eq := funext (sto_of_stor (congrFun (fromState st)) s.currentTarget)
  rw [eq]; exact epoch

end Blanc.Lift.FlatSafeOwner.Live
