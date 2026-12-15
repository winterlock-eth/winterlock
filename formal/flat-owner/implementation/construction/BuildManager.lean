import FlatV.BuildRelay
import FlatV.BuildEvents
import FlatV.BuildBegin

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct stamp)
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile}

private def Registered (G : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ u m g, Pinned u ∧ m.size = 3328 ∧ Mem.Wf m ∧
    mword m 64 = Nat.toB256 3136 ∧ G ≤ g ∧ o = .returned (St u S m g)

private theorem relay (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1632) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1632)
    (key : Edit.MemoryKey M 1440 (initialFields (profileHash p) pk))
    (before : Staged s b p pk 8) (dis : Distinct s p pk) (pin : Pinned b)
    (nz : stamp s p pk ≠ 0) (dated : FlatSafeOwner.Init.historyRoot s p pk ≠ 0)
    (room : S.length ≤ 12) (gas : 325000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G) t_04e0_c17
      (Registered (G-322000) S) := by
  refine build_relay fork write size wf fp key before dis pin nz room (by omega) ?_
  intro u m g k a pin sz wm fm cost
  obtain ⟨v,n,h,pin',sz',wn,fn,spent,run⟩ :=
    build_events (G := g) (k := k) (q := Nat.toB256 2848) (stamp := stamp s p pk)
      (a := a) (hp := Nat.toB256 2112) (c := Nat.toB256 0)
      (t := Nat.toB256 (Edit.factHash 0 (profileHash p))) (e := Nat.toB256 0)
      (v := Nat.toB256 0) (h := tag) (S := S) fork write sz wm fm dated pin (by omega) (by omega)
  exact ⟨_,⟨v,n,h,pin',sz',wn,fn,by omega,rfl⟩,run⟩

theorem build_manager (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1088) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1088)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (pin : Pinned b) (nz : stamp s p pk ≠ 0) (dated : FlatSafeOwner.Init.historyRoot s p pk ≠ 0)
    (room : S.length ≤ 6) (gas : 415000 ≤ G) :
    ∃ u m g, Pinned u ∧ m.size = 3328 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 3136 ∧
      G ≤ g+410000 ∧ SFunc.RunExact prog s (St b (Nat.toB256 0 ::
        Nat.toB256 (Edit.factHash 0 (profileHash p)) :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G)
          t_035a_c13 (.returned (St u S m g)) := by
  suffices q : Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 (Registered (G-410000) S) by
    obtain ⟨_,⟨u,m,g,pin',sz,wm,fm,cost,rfl⟩,run⟩ := q
    exact ⟨u,m,g,pin',sz,wm,fm,by omega,run⟩
  refine build_begin fork write size wf fp plan stored dis pin room (by omega) ?_
  intro c m g pin st sz wm fm key cost
  obtain ⟨_,⟨u,n,h,pin',sn,wn,fn,paid,rfl⟩,run⟩ :=
    relay (G := g-24) (tag := Nat.toB256 1241)
      (S := Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S)
      fork write sz wm fm key st dis pin nz dated (by wroom) (by omega)
  rw [show g = g-24+24 by omega]
  fwalk 6
  fby rx_callRet (fs := prog) (j := 17) rfl run
  rw [Nat.sub_sub,Nat.sub_le_iff_le_add] at paid
  refine Reaches.pay 19 (by omega) fun gLast eq => ?_
  fwalk 6
  refine ⟨_,?_,rx_ret⟩
  exact ⟨u,n,gLast,pin',sn,wn,fn,by rw [Nat.sub_le_iff_le_add]; omega,rfl⟩

end Blanc.Lift.Init.Member
