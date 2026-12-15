import FlatV.LiveDigestDomain
import FlatV.UpdateOpeningLookup

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b before : Devm} {M : Mem} {G start budget z op f δ extra : Nat}
  {dom body tag : B256} {S : List B256}

/-- Mutations have already checked the signer row and may use unaligned memory.
Public views can also read a stale row. They start with aligned scratch memory
and budget for one additional blank row. -/
inductive Signer (s : Sevm) (before : Devm) (z free : Nat) : Nat → Nat → Prop
  | checked (mgr : FreshRow s before z) {δ} : Signer s before z free δ 0
  | view (width : z < 2^128) (bound : free ≤ 4096) : Signer s before z free 0 10000

def GrantOut (before : Devm) (S : List B256) (start budget free δ extra : Nat) (o : Outcome) : Prop :=
  ∃ e, (e = 0 ∨ e = 320 ∧ extra = 10000) ∧ DigestOut before S start (budget+extra) (free+e) δ o

private theorem anyRow (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+832 ≤ 4096) (al : f%32=0)
    (valid : op < 7) (width : z < 2^128) (same : b.state = before.state)
    (stack : S.length ≤ 32) (gas : 42100 ≤ G) (spent : start+32100 ≤ G+budget) :
    Reaches prog s (St b (dom :: Nat.toB256 0 :: body :: Nat.toB256 z ::
      Nat.toB256 op :: tag :: S) M G) t_1873_c139 (GrantOut before S start budget (f+832) 0 10000) := by
  have room : Room M f (320+(320+(320+2048))) := ⟨wf,fp,low,by omega⟩
  obtain ⟨c,m,h,i,cost,state,layout,sz,frame,_,lookup⟩ := Update.lookupSized
    (b := b) (G := G-24) (tag := Nat.toB256 6270)
    (S := Nat.toB256 z :: Nat.toB256 op :: dom :: Nat.toB256 0 :: body ::
      Nat.toB256 z :: Nat.toB256 op :: tag :: S)
    fork room (by omega) width (by wroom) (by omega)
  obtain ⟨N,word,g,paid,sz',wf',fp',tail⟩ := digestPack (s := s) (b := c) (G := h) (δ := 0)
    (z := Nat.toB256 z) (dom := dom) (body := body) (tag := tag) (S := S)
    (M := m) (i := i) sz frame.room.wf (by omega) (by omega) (by omega) (by decide)
    valid (by omega) frame.room.free (by wroom)
  have offset : i+320+192 = f+832+(i-(f+320)) := by omega
  rw [offset] at fp' sz'
  refine ⟨_,⟨i-(f+320),by omega,c,N,word,g,by omega,state.trans same,sz',wf',fp',rfl⟩,?_⟩
  rw [show G = G-24+24 by omega]
  owalk 6
  exact rx_callRet rfl lookup tail

theorem grantDomain (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+δ) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f)
    (low : 128 ≤ f) (hi : f+992 ≤ 65536) (al : (f+δ)%32=0) (small : δ<32)
    (valid : op < 7) (mgr : Signer s before z (f+992) δ extra) (same : b.state = before.state)
    (stack : S.length ≤ 32) (gas : 37000+extra ≤ G) (spent : start+37000 ≤ G+budget) :
    Reaches prog s (St b (body :: Nat.toB256 z :: Nat.toB256 op :: tag :: S)
      M G) t_180c_c96 (GrantOut before S start budget (f+992) δ extra) := by
  cases mgr with
  | checked fresh =>
    obtain ⟨o,out,run⟩ := digestDomain (body:=body) (tag:=tag) (S:=S) fork size wf fp low hi
      al small valid fresh same stack gas spent
    exact ⟨o,⟨0,Or.inl rfl,out⟩,run⟩
  | view width bound =>
    refine domainThen (reserve:=42100) fork size wf fp low hi al small stack gas ?_
    intro c m dom g state sz wm fm left paid
    exact anyRow (f:=f+160) fork sz wm fm (by omega) bound (by omega) valid width
      (state.trans same) stack left (by omega)

end Blanc.Lift.FlatSafeOwner.Live
