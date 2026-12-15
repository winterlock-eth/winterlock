import FlatV.LiveDigestDomain
import FlatV.SignProof

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {s : Sevm} {b before : Devm} {M : Mem} {f i G start : Nat}
    {tag : B256} {S : List B256}

theorem statement (fork : CoveredFork s.benvStat.fork)
    (size : M.size = i+224+30) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 i)
    (lo : 128 ≤ i) (hi : i ≤ 2000) (al : (i+30)%32=0)
    (fresh : FreshRow s before (Sign.row s)) (same : b.state = before.state)
    (stack : S.length ≤ 29) (gas : 39000 ≤ G) (spent : start ≤ G+3000) :
    Reaches prog s (St b (Nat.toB256 2106 :: Nat.toB256 (i+224) ::
      Nat.toB256 (Sign.row s) :: Nat.toB256 6 :: Nat.toB256 2133 :: Nat.toB256 0 ::
      Nat.toB256 f :: tag :: S) M G) (.callNext 126 t_0855_c7)
      (DigestOut before S start 42000 (i+1216) 30) := by
  obtain ⟨_,⟨u,m,word,g,left,state,sz,wm,fm,rfl⟩,call⟩ :=
    digestBody (f:=i) (n:=192) (δ:=30) (z:=Sign.row s) (op:=6) (tag:=Nat.toB256 2133)
      (G:=G-8) (start:=G-8) (budget:=38000)
      (S:=Nat.toB256 0 :: Nat.toB256 f :: tag :: S)
      fork size wf fp lo (by omega) (by omega) (by decide) (by decide) (by decide)
      fresh same (by wroom) (by omega) (by omega)
  refine ⟨_,⟨u,m,word,g-19,by omega,state,sz,wm,fm,rfl⟩,?_⟩
  rw [show G = G-8+8 by omega]
  refine rx_callRet rfl call ?_
  rw [show g = g-19+19 by omega]
  owalk 5
  rw [Nat.add_sub_cancel]
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live.Vote
