import FlatV.LiveDigestPack
import FlatV.LiveRow
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start budget z op f δ : Nat}
  {dom body tag : B256} {S : List B256}

structure FreshRow (s : Sevm) (b : Devm) (z : Nat) : Prop where
  width : z < 2^128
  era : words s b 0 % 2^64 = (stored s b z).era
  epoch : rowHead (words s b) z = (stored s b z).epoch

def DigestOut (before : Devm) (S : List B256) (start budget free δ : Nat) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem) (word : B256) (g : Nat), start ≤ g+budget ∧
    u.state = before.state ∧ m.size = free+δ ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 free ∧
    o = .returned (St u (word :: S) m g)

/-- A current row returns the second allocation, even if the free pointer is unaligned. -/
theorem digestRow (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+δ) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+832 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (valid : op < 7) (mgr : FreshRow s before z) (same : b.state = before.state)
    (stack : S.length ≤ 32) (gas : 32100 ≤ G) (spent : start+32100 ≤ G+budget) :
    Reaches prog s (St b (dom :: Nat.toB256 0 :: body :: Nat.toB256 z ::
      Nat.toB256 op :: tag :: S) M G) t_1796_c139 (DigestOut before S start budget (f+832) δ) := by
  have room : Room M f (320+(320+(320+0))) := ⟨wf,fp,low,by omega⟩
  have stor : b.getStor = before.getStor := by
    funext a
    show (b.state.get a).stor = (before.state.get a).stor
    rw [same]
  have w : sto b s.currentTarget = words s before := funext (sto_of_stor (congrFun stor) _)
  obtain ⟨c,m,h,cost,state,sz,frame,_,lookup⟩ := row_lookup
    (pad := δ) (b := b) (G := G-24) (tag := Nat.toB256 6049)
    (S := Nat.toB256 z :: Nat.toB256 op :: dom :: Nat.toB256 0 :: body ::
      Nat.toB256 z :: Nat.toB256 op :: tag :: S)
    fork room mgr.width (by rw [w]; exact mgr.era) (by rw [w]; exact mgr.epoch)
    (by omega) (by omega) (by omega) (by omega) al small (by wroom) (by omega)
  obtain ⟨N,word,g,paid,sz',wf',fp',tail⟩ := digestPack (s := s) (b := c) (G := h) (δ := δ)
    (z := Nat.toB256 z) (dom := dom) (body := body) (tag := tag) (S := S)
    (M := m) (i := f+320) (by omega) frame.room.wf (by omega) (by omega) (by omega) small
    valid (by omega) frame.room.free (by wroom)
  refine ⟨_,⟨c,N,word,g,by omega,state.trans same,sz',wf',fp',rfl⟩,?_⟩
  rw [show G = G-24+24 by omega]
  owalk 6
  exact rx_callRet rfl lookup tail

end Blanc.Lift.FlatSafeOwner.Live
