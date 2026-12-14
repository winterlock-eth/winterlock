import FlatV.LiveDigestPack
import FlatV.LiveRow
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start budget : Nat}
  {dom body tag : B256} {S : List B256}

def DigestOut (before : Devm) (S : List B256) (start budget : Nat) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (word : B256) (g : Nat), start ≤ g+budget ∧
    u.state = before.state ∧ m.size = 2688 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2688 ∧
    o = .returned (St u (word :: S) m g)

/-- The digest helper takes a fresh row, so the two 320-byte allocations
are sufficient. The stale-row branch is excluded by the manager facts. -/
theorem digestRow (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 1856) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1856)
    (mgr : CanManage s before (cdw s 4)) (same : b.state = before.state)
    (stack : S.length ≤ 24) (gas : 31000 ≤ G) (spent : start+31000 ≤ G+budget) :
    Reaches prog s (St b (dom :: Nat.toB256 0 :: body :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 3 :: tag :: S) M G) t_1796_c139 (DigestOut before S start budget) := by
  have room : Room M 1856 (320+(320+(320+0))) := ⟨wf,fp,by decide,by decide⟩
  have stor : b.getStor = before.getStor := by
    funext a
    show (b.state.get a).stor = (before.state.get a).stor
    rw [same]
  have w : sto b s.currentTarget = words s before := funext (sto_of_stor (congrFun stor) _)
  obtain ⟨c,m,h,cost,state,sz,frame,_,lookup⟩ := row_lookup
    (pad := 0) (b := b) (G := G-24) (tag := Nat.toB256 6049)
    (S := Nat.toB256 (cdw s 4) :: Nat.toB256 3 :: dom :: Nat.toB256 0 :: body ::
      Nat.toB256 (cdw s 4) :: Nat.toB256 3 :: tag :: S)
    fork room mgr.width (by rw [w]; exact mgr.era) (by rw [w]; exact mgr.epoch)
    (by omega) (by omega) (by decide) (by omega) (by decide) (by decide)
    (by wroom) (by omega)
  obtain ⟨N,word,sz',wf',fp',tail⟩ := digestPack (s := s) (b := c) (G := h-377)
    (z := Nat.toB256 (cdw s 4)) (dom := dom) (body := body) (tag := tag) (S := S)
    (M := m) (by omega) frame.room.wf frame.room.free (by wroom)
  rw [Nat.sub_add_cancel (by omega : 377 ≤ h)] at tail
  refine ⟨_,⟨c,N,word,h-377,by omega,state.trans same,sz',wf',fp',rfl⟩,?_⟩
  rw [show G = G-24+24 by omega]
  owalk 6
  exact rx_callRet rfl lookup tail

end Blanc.Lift.FlatSafeOwner.Live
