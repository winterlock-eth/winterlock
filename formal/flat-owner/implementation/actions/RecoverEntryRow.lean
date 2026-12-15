import FlatV.RecoverEntryRelease

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem issuer (fork : CoveredFork s.benvStat.fork)
    (fresh : FreshRow s b (cdw s 4)) (enabled : Enabled s b (stored s b (cdw s 4)).id)
    (rights : (stored s b (cdw s 4)).rights = 32 ∨ (stored s b (cdw s 4)).rights.testBit 0 = true)
    (stack : S.length ≤ 2) (gas : 120000 ≤ G)
    (tail : ∀ u m g f, u.state=b.state → G≤g+120000 → Room m f 2048 → m.size=f →
      f%32=0 → 768≤f → f≤2000 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      mword m 608 = Nat.toB256 (stored s b (cdw s 4)).material →
      mword m 704 = Nat.toB256 (stored s b (cdw s 4)).height →
      Reaches prog s (St u (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0aa9_c66 P) :
    Reaches prog s (St b (Reset.args s ++ tag :: S) startMem G) t_0a83_c66 P := by
  let input := Reset.args s ++ tag :: S
  have short : input.length ≤ 12 := by
    simp only [input,Reset.args,List.length_cons,List.length_append,List.length_nil]
    omega
  obtain ⟨c,m,g,paid,st,sz,frame,_,lookup⟩ :=
    row_lookup (G:=G-20) (pad:=0) (n:=192) (tag:=Nat.toB256 2701)
      (S:=Nat.toB256 0 :: input) fork startRoom fresh.width fresh.era fresh.epoch
      (by rw [startSize]) (by rw [startSize]) (by decide)
      (by rw [startSize]) (by decide) (by decide) (by wroom) (by omega)
  rw [startSize] at sz
  change m.size=768 at sz
  change RowFrame m 448 192 (stored s b (cdw s 4)) at frame
  have push := fork.rules_push0
  rw [show G = G-20+20 by omega]
  simp only [Reset.args,List.cons_append,List.nil_append]
  fwalk 5
  fby rx_callRet rfl lookup
  rw [show g=g-66+66 by omega]
  fwalk 2
  fby rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl sz (by decide) (by decide) frame.ptr (by wroom)
  fwalk 2
  fby rx_mloadN (i':=736) (v:=Nat.toB256 (stored s b (cdw s 4)).rights)
    rfl sz (by decide) (by decide) frame.rights (by wroom)
  fwalk 8
  by_cases recover : (stored s b (cdw s 4)).rights = 32
  · fby rx_bs (by rw [recover]; decide)
    exact tail c m _ 768 st (by omega) ⟨frame.room.wf,frame.room.free,by decide,by decide⟩
      sz (by decide) (by decide) (by decide) frame.ptr frame.stamp frame.id frame.material frame.height
  have bound : (stored s b (cdw s 4)).rights < 256 := Nat.mod_lt _ (by decide)
  fby rx_bz (by onorm; rw [mask8]; omega)
  have mgr : CanManage s b (cdw s 4) :=
    ⟨fresh.width,fresh.era,fresh.epoch,rights.resolve_left recover,enabled⟩
  have room : Room m 768 (1152+2048) := ⟨frame.room.wf,frame.room.free,by decide,by decide⟩
  obtain ⟨u,n,h,cost,state,size,r,keep,checked⟩ := manager (δ:=0) (G:=g-66) (tag:=Nat.toB256 2729)
    (S:=Nat.toB256 448 :: input) fork room (by omega) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide) (mgr.same st) (by wroom) (by omega)
  unfold input
  simp only [Reset.args,List.cons_append,List.nil_append]
  fwalk 3
  fby rx_callRet rfl checked
  exact tail u n h 1600 (state.trans st) (by omega) r (by omega)
    (by decide) (by decide) (by decide)
    ((keep 448 (by decide) (by decide)).trans frame.ptr)
    ((keep 480 (by decide) (by decide)).trans frame.stamp)
    ((keep 576 (by decide) (by decide)).trans frame.id)
    ((keep 608 (by decide) (by decide)).trans frame.material)
    ((keep 704 (by decide) (by decide)).trans frame.height)

end Blanc.Lift.FlatSafeOwner.Live.Recover
