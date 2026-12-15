import FlatV.UpdateFactPack
import FlatV.UpdateFactFinish

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f n r id G pad : Nat} {tag : B256}
    {S : List B256}

/-- Commit the profile and its role in the registration, for either edit or reset. -/
theorem fact (fork : CoveredFork s.benvStat.fork) (room : Room M f (128+n))
    (near : f ≤ M.size+32) (upper : M.size ≤ f+63) (al : M.size%32=0)
    (hi : f+128 ≤ 81920) (af : (f+pad)%32=0) (small : pad<32)
    (valid : r < 7) (nonzero : factHash r id ≠ 0) (stack : S.length ≤ 28) (gas : 2000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+2000 ∧ m.size=f+128+pad ∧ Room m (f+128) n ∧
      Keeps M m f ∧ SFunc.RunExact prog s (St b (Nat.toB256 id :: Nat.toB256 r :: tag :: S) M G)
        t_18b6_c100 (.returned (St b (Nat.toB256 (factHash r id) :: S) m g)) := by
  have push := fork.rules_push0
  have low := room.low
  obtain ⟨m,g,cost,sz,rm,keep,eq,pack⟩ :=
    factPack (G:=G-50) (b:=b) (tag:=Nat.toB256 6380)
      (S:=0 :: Nat.toB256 id :: Nat.toB256 r :: tag :: S) (id:=id)
      room near upper al hi af small valid (by wroom) (by omega)
  obtain ⟨t,h,paid,size,sp,rest,finish⟩ :=
    factFinish (n:=96) (u:=n) (pad:=pad) (G:=g) (b:=b) (zero:=0) (x:=Nat.toB256 id)
      (y:=Nat.toB256 r) (S:=S) (tag:=tag) fork rm (by omega) (by omega) (by omega)
      (by decide) (by rw [eq]; exact nonzero) (by omega) (by omega)
  rw [show f+32+96=f+128 by omega,eq] at finish
  rw [show f+32+96=f+128 by omega] at sp
  refine ⟨t,h,by omega,by omega,sp,keep.thenKeep rest le_rfl,?_⟩
  rw [show G = G-50+50 by omega]
  owalk 6
  refine rx_mloadN (i':=64) rfl rfl al (by omega) room.free (by wroom) ?_
  owalk 8
  rw [show Bytes.toB256 [32] + Nat.toB256 f = Nat.toB256 (f+32) by
    change Nat.toB256 32 + _ = _
    rw [add_eq,Nat.add_comm]]
  exact rx_callRet rfl pack finish

end Blanc.Lift.FlatSafeOwner.Live.Update
