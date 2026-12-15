import FlatV.VoteAllocateMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {S : List B256}

private theorem allocateTail {a b1 c d e k i j l tag t dst : B256} {start : Nat}
    (fr : Room M (f+192) (100000-192)) (sz : M.size = f+192+30)
    (vote : Sign.VoteAt s M f (Sign.asked s) (Sign.voteNonce s))
    (stack : S.length ≤ 7) (gas : 8 ≤ G) (spent : start ≤ G+4992)
    (tail : CheckVote s b f start) :
    Reaches prog s (St b (dst :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: t :: a :: b1 :: c :: d :: e :: k :: i :: j ::
      l :: tag :: S) M G) (.callNext 105 t_17ff_c26) (Allocated S) := by
  obtain ⟨u,N,h,p,x,y,sp,lower,upper,al,left,run⟩ := tail M (G-8) t
    (a :: b1 :: c :: d :: e :: k :: i :: j :: l :: tag :: S) (by omega) fr sz vote
    (by simp only [List.length_cons]; omega)
  refine ⟨.returned (St u S N (h-31)),⟨u,N,h-31,p,sp,lower,upper,al,by omega,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet (j := 105) (g := t_26cb_c105) rfl run ?_
  rw [show h = h-31+31 by omega,Nat.add_sub_cancel]
  owalk 12
  exact rx_ret

theorem allocateCall {a b1 c d e k i j l tag t dst : B256} {start : Nat}
    (atFree : f = if Sign.kind s = 2 then 450 else 770)
    (room : Room M f 100000) (aligned : M.size%32=0) (lo : f ≤ M.size) (hi : M.size ≤ f+63)
    (stack : S.length ≤ 7) (gas : 8 ≤ G) (spent : start ≤ G+4992)
    (tail : CheckVote s b f start) :
    Reaches prog s (St b (dst :: Nat.toB256 (Sign.proofLen s) ::
      Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: t :: a :: b1 :: c :: d :: e :: k :: i :: j ::
      l :: tag :: S) (voteMem s M f) G) (.callNext 105 t_17ff_c26) (Allocated S) := by
  have r : Room M f (192+(100000-192)) := by rw [show 192+(100000-192) = 100000 by decide]; exact room
  obtain ⟨fr,sz,vote⟩ := voteMemFrame (s := s) (M := M) (f := f) (k := 100000-192) atFree r aligned lo hi
  exact allocateTail fr sz vote stack gas spent tail

end Blanc.Lift.FlatSafeOwner.Live.Vote
