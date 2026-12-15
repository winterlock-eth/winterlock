import FlatV.GrantDomain

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b u : Devm} {M : Mem} {f n op G δ extra : Nat} {tag : B256}
    {S : List B256} {k : SFunc} {P : Outcome → Prop}

/-- Both two-party methods seal the encoded statement, call the domain
helper and return through a method-specific stack cleanup. -/
theorem sealGrant (fork : CoveredFork s.benvStat.fork)
    (size : M.size = f+32+n+δ) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (low : 128 ≤ f)
    (upper : f+32+n+992 ≤ 65536) (al : M.size%32=0) (small : δ<32)
    (count : ceilDiv n 32 ≤ 10) (valid : op < 7)
    (mgr : Signer s b (cdw s 4) (f+32+n+992) δ extra) (same : u.state = b.state)
    (stack : S.length ≤ 30) (gas : 39000+extra ≤ G)
    (tail : ∀ (v : Devm) (m : Mem) word g e, (e = 0 ∨ e = 320 ∧ extra = 10000) →
      G ≤ g+38000+extra → v.state = b.state → m.size = f+32+n+992+e+δ →
      Mem.Wf m → mword m 64 = Nat.toB256 (f+32+n+992+e) →
      Reaches prog s (St v (word :: S) m g) k P) :
    Reaches prog s (St u (Nat.toB256 (f+32+n) :: Nat.toB256 (cdw s 4) ::
      Nat.toB256 op :: tag :: S) M G)
      (.dest (hashBuffer (.next (.push [0x17,0x2f] (by decide)) (.callNext 95 k)))) P := by
  fpay 1
  fwalk 1
  refine hash_buffer size wf low (by omega) al fp (by wroom) (by omega) ?_
  intro m word g sz wm fm cost
  obtain ⟨_,⟨e,offset,v,N,signed,h,left,state,ms,wn,fn',rfl⟩,call⟩ :=
    grantDomain (f:=f+32+n) (δ:=δ) (body:=word) (tag:=tag) (S:=S)
      (G:=g-11) (start:=g-11) (budget:=37000)
      fork (by omega : m.size = _) wm fm (by omega) upper (by omega) small valid mgr same
      (by omega) (by omega) (by omega)
  rw [show g = g-11+11 by omega]
  fwalk 1
  fby rx_callRet rfl call
  exact tail v N signed h e offset (by omega) state ms wn fn'

end Blanc.Lift.FlatSafeOwner.Live
