import FlatV.BuildManager
import FlatV.BuildPrepare
import FlatV.BuildReturn

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct stamp)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile}

def Funded (n : Nat) (o : Outcome) : Prop :=
  ∃ raw, o = .halted raw ∧ n ≤ raw.gasLeft

theorem build_book (image : s.code = creation (args p pk)) (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = 832) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 832) (fields : Config.ProfileAt M 384 p)
    (reuse : p.oneTime = false) (bounds : Bounds p pk) (empty : ∀ j, words s b j = 0)
    (pin : Pinned b) (fact : Edit.factHash 0 (profileHash p) ≠ 0)
    (dis : Distinct s p pk) (nz : stamp s p pk ≠ 0) (dated : FlatSafeOwner.Init.historyRoot s p pk ≠ 0)
    {reserve : Nat} (gas : reserve+572000 ≤ G) :
    Reaches prog s (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,Nat.toB256 384,
      Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M G) t_0110_c9 (Funded reserve) := by
  refine build_prepare fork write size wf fp fields reuse bounds empty pin fact (by omega) ?_
  intro c m g pin st sz wm fm pl cost
  obtain ⟨u,n,h,pin',sn,wn,fn,paid,run⟩ :=
    build_manager (G := g) (tag := Nat.toB256 452) (S := tail p pk)
      fork write sz wm fm pl st dis pin nz dated (by simp [tail]) (by omega)
  obtain ⟨raw,done,left⟩ := build_return (G := h) (x := Nat.toB256 (profileHash p))
    (y := Nat.toB256 pk) (z := Nat.toB256 384) (u := Nat.toB256 pk) (v := Nat.toB256 384)
    image fork pin' sn wn fn (by omega)
  exact ⟨_,⟨raw,rfl,by omega⟩,rx_callRet rfl run done⟩

end Blanc.Lift.Init.Member
