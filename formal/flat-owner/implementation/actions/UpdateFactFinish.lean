import FlatV.LiveDigestSeal

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f n u G pad : Nat} {tag zero x y : B256}
    {S : List B256}

/-- The fact and the final registration stamp share this rejection of zero. -/
theorem factFinish (fork : CoveredFork s.benvStat.fork) (room : Room M f (32+n+u))
    (size : M.size = f+32+n+pad) (al : M.size%32=0) (hi : f+32+n ≤ 100000)
    (small : n≤160) (nonzero : kec (M.read (f+32) n).1 ≠ 0)
    (stack : S.length≤32) (gas : 300 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+300 ∧ m.size = M.size ∧ Room m (f+32+n) u ∧ Keeps M m f ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (f+32+n) :: zero :: x :: y :: tag :: S) M G)
        t_18ec_c100 (.returned (St b (Nat.toB256 (kec (M.read (f+32) n).1) :: S) m g)) := by
  let P := fun o => ∃ (m : Mem) (g : Nat), G ≤ g+300 ∧ m.size = M.size ∧ Room m (f+32+n) u ∧ Keeps M m f ∧
    o = Outcome.returned (St b (Nat.toB256 (kec (M.read (f+32) n).1) :: S) m g)
  suffices Reaches prog s (St b (Nat.toB256 (f+32+n) :: zero :: x :: y :: tag :: S) M G)
      t_18ec_c100 P by
    obtain ⟨_,⟨m,g,cost,sz,rm,keep,rfl⟩,run⟩ := this
    exact ⟨m,g,cost,sz,rm,keep,run⟩
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  have low := room.low
  have upper := room.high
  have count : ceilDiv n 32 ≤ 5 := by unfold ceilDiv; split <;> omega
  fpay 1
  fwalk 1
  refine hash_value (F:=tailAt 19 t_18ec_c100) size room.wf low hi al room.free (by wroom)
    (by omega) ?_
  intro m word g sz wf fp cost eq keep
  rw [eq]
  generalize he : kec (M.read (f+32) n).1 = hash at nonzero ⊢
  have hb : hash < 2^256 := by rw [← he]; exact B256.toNat_lt _
  fpay 50
  rename_i h left
  fwalk 8
  fby rx_branchTo_succ (g:=t_0855_c7) (by onorm; omega) rfl
  fwalk 5
  unfold P
  rw [he]
  exact ⟨_,⟨m,h,by omega,sz,⟨wf,fp,by omega,by omega⟩,keep,rfl⟩,rx_ret⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
