import FlatV.VoteReady

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b : Devm} {M : Mem} {f i G idx : Nat} {tag : B256}
    {S : List B256}

def Returned (S : List B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (N : Mem) (h j : Nat) (x y : B256), Room N j 32 ∧ j ≤ N.size ∧
    N.size ≤ 50000 ∧ N.size%32=0 ∧ 1100 ≤ h ∧ o = .returned (St u (x :: y :: S) N h)

theorem finish {j : Nat} (room : Room M j 100000) (inside : i+320 ≤ j)
    (lo : j ≤ M.size) (high : M.size ≤ 50000) (al : M.size%32=0)
    (stack : S.length ≤ 20) (gas : 1200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: tag :: S) M G)
      t_2909_c51 (Returned S) := by
  fpay 57
  fwalk 2
  fby rx_mloadN (i' := i+128) (v := mword M (i+128)) (by onorm) rfl al (by omega) rfl (by wroom)
  fwalk 4
  fby rx_mloadN (i' := i+32) (v := mword M (i+32)) (by onorm)
    rfl al (by omega) rfl (by wroom)
  fwalk 11
  refine ⟨_,?_,rx_ret⟩
  refine ⟨b,M,_,j,_,_,⟨room.wf,room.free,room.low,by omega⟩,lo,high,al,?_,rfl⟩
  omega

end Blanc.Lift.FlatSafeOwner.Live.Vote
