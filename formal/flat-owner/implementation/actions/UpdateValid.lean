import FlatV.UpdateValidOneTime
import FlatV.UpdateValidReusable
import FlatV.LiveActive
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad G n : Nat} {tag : B256}
    {S : List B256}

private theorem permitPolicy {N : Mem} {start : Nat} {entry : SFunc} {k : B256}
    (sz : N.size=M.size) (rm : Room N f n) (keep : Keeps M N f) (spent : start ≤ G+4000)
    (path : Reaches prog s (St (afterSload s b k) (Nat.toB256 68 :: tag :: S) N G) entry
      (Permitted (afterSload s b k) G N S)) :
    Reaches prog s (St (afterSload s b k) (Nat.toB256 68 :: tag :: S) N G) entry
      (fun o => ∃ c m g, start ≤ g+7000 ∧ c.state=b.state ∧ m.size=M.size ∧
        Room m f n ∧ Keeps M m f ∧ o = .returned (St c S m g)) := by
  obtain ⟨_,⟨g,left,rfl⟩,run⟩ := path
  exact ⟨_,⟨_,_,_,by omega,loadedState _ _ _,sz,rm,keep,rfl⟩,run⟩

private theorem policy (fork : CoveredFork s.benvStat.fork)
    (room : Room M f n) (lo : 96 ≤ M.size) (al : M.size%32=0)
    (rights : cdw s 228 ≤ 32) (kind : EnrollmentKind s b 68)
    (stack : S.length ≤ 15) (gas : 7000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 68 :: tag :: S) M G) t_1dc4_c34
      (fun o => ∃ c m g, G ≤ g+7000 ∧ c.state=b.state ∧ m.size=M.size ∧
        Room m f n ∧ Keeps M m f ∧ o = .returned (St c S m g)) := by
  have push := fork.rules_push0
  fpay 120
  fwalk 6
  onorm
  scratch0 al, lo
  fwalk 2
  scratch32 al, lo
  fwalk 2
  scratchK al, lo, (cdw s 68), 4
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 60
  fwalk 4
  obtain ⟨sz,rm,kept⟩ := scratchFrame (u := Nat.toB256 (cdw s 68)) (v := Nat.toB256 4) room lo
  rcases kind with ⟨one,ok⟩ | ⟨reusableFlag,ok⟩
  · change sto b s.currentTarget (mapSlot (cdw s 68) 4 + 5) % 2^8 ≠ 0 at one
    fby rx_bz (by onorm; rw [Nat.and_comm, and_8,Nat.add_comm 5]; omega)
    refine permitPolicy sz rm kept (by omega) ?_
    exact oneTime fork stack ok (by omega)
  · change sto b s.currentTarget (mapSlot (cdw s 68) 4 + 5) % 2^8 = 0 at reusableFlag
    fby rx_bs (by onorm; rw [Nat.and_comm, and_8,Nat.add_comm 5]; omega)
    refine permitPolicy sz rm kept (by omega) ?_
    exact reusable fork stack ok (by omega) (by omega)

/-- For an enabled profile, the one-time byte selects the matching
enrollment checks. All prior memory objects and the account state survive. -/
theorem valid (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (near : f≤M.size+32) (upper : M.size≤f+63) (aligned : M.size%32=0)
    (hi : f≤80000) (af : (f+pad)%32=0) (small : pad<32)
    (_fits : Edit.Fits s 68) (enabled : Enabled s b (cdw s 68))
    (material : cdw s 100 ≠ 0) (nonzero : 0 < cdw s 228) (rights : cdw s 228 ≤ 32)
    (kind : EnrollmentKind s b 68) (stack : S.length ≤ 15) (gas : 50000 ≤ G) :
    ∃ c m g, G ≤ g+50000 ∧ c.state=b.state ∧ m.size=f+192+pad ∧ Room m (f+192) n ∧
      Keeps M m f ∧ SFunc.RunExact prog s (St b (Nat.toB256 68 :: tag :: S) M G)
        t_1d3d_c122 (.returned (St c S m g)) := by
  have low := room.low
  obtain ⟨u,N,h,left,st,size,free,keep,checked⟩ :=
    active (δ := pad) (G := G-21) (tag := Nat.toB256 7495) (S := Nat.toB256 68 :: tag :: S)
      fork room (by omega) near (by omega) aligned (by omega) af small enabled.gate
      enabled.checked enabled.adapter enabled.dependency (by wroom) (by omega)
  have eq := funext (sto_of_stor (congrFun (fromState st)) s.currentTarget)
  have policyKind : EnrollmentKind s u 68 := by
    unfold EnrollmentKind oneTimeByte
    rw [eq]
    exact kind
  obtain ⟨_,⟨c,m,g,cost,state,sz,rm,k,rfl⟩,done⟩ :=
    policy (tag := tag) (G := h-429) fork free (by omega) (by omega) rights policyKind stack (by omega)
  refine ⟨c,m,g,by omega,state.trans st,by omega,rm,keep.thenKeep k (by omega),?_⟩
  rw [show G = G-21+21 by omega]
  owalk 5
  onorm
  refine rx_callRet rfl checked ?_
  rw [show h = h-429+429 by omega]
  owalk 4
  refine rx_btz (by decide) ?_
  owalk 9
  refine rx_btz (by onorm; omega) ?_
  owalk 9
  refine rx_callRet rfl (uint8 (off := 228) fork (by wroom) (by decide) (by omega)) ?_
  owalk 7
  refine rx_btz (by onorm; rw [mask8]; omega) ?_
  owalk 10
  refine rx_callRet rfl (uint8 (off := 228) fork (by wroom) (by decide) (by omega)) ?_
  owalk 7
  refine rx_bs (by onorm; rw [mask8]; omega) ?_
  exact done

end Blanc.Lift.FlatSafeOwner.Live.Update
