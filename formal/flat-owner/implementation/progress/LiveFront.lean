import FlatV.LiveManager
import FlatV.LiveDigest
import FlatV.LiveDecode

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {z : Nat} {M : Mem} {G : Nat}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

private theorem sameStorage (s : Sevm) (same : u.state = b.state) :
    sto u s.currentTarget = sto b s.currentTarget := by
  have eq : u.getStor = b.getStor := by
    funext a
    show (u.state.get a).stor = (b.state.get a).stor
    rw [same]
  exact funext (sto_of_stor (congrFun eq) s.currentTarget)

theorem CanManage.same (mgr : CanManage s b z) (st : u.state = b.state) :
    CanManage s u z := by
  have eq : words s u = words s b := sameStorage s st
  have storedEq : stored s u z = stored s b z := by unfold stored; rw [eq]
  refine ⟨mgr.width,?_,?_,?_,?_⟩
  · rw [eq,storedEq]; exact mgr.era
  · rw [eq,storedEq]; exact mgr.epoch
  · rw [storedEq]; exact mgr.bit
  rw [storedEq]
  exact mgr.enabled.same st

def retireWord (s : Sevm) (b : Devm) :=
  let w := sto b s.currentTarget
  Nat.toB256 (retirementHash s (w 1) (lookupData w (cdw s 4)).stamp (oldEpoch w (cdw s 36)))

/-- The signer manages another group. Read its current key and retain its
fields below the digest buffer for the verifier call. -/
theorem retireFront (fork : CoveredFork s.benvStat.fork) (room : Room M 128 1152)
    (size : M.size = 96) (mgr : CanManage s b (cdw s 4)) (group : cdw s 36 < 2^64)
    (diff : cdw s 4 / 2^64 ≠ cdw s 36) (stack : S.length ≤ 3) (gas : 170000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, u.state = b.state → m.size = 2688 → Mem.Wf m →
      mword m 64 = Nat.toB256 2688 →
      mword m 1408 = Nat.toB256 (stored s b (cdw s 4)).id →
      mword m 1440 = Nat.toB256 (stored s b (cdw s 4)).material →
      mword m 1536 = Nat.toB256 (stored s b (cdw s 4)).height →
      G ≤ g+170000 →
      Reaches prog s (St u (Nat.toB256 5209 :: proofLen s :: proofPtr s :: Nat.toB256 0 ::
        retireWord s b :: Nat.toB256 1408 :: Nat.toB256 4610 :: Nat.toB256 (cdw s 100) ::
        proofLen s :: proofPtr s :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S)
        m g) (.callNext 92 t_1202_c59) P) :
    Reaches prog s (St b (Nat.toB256 (cdw s 100) :: proofLen s :: proofPtr s ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_1177_c59 P := by
  let args := Nat.toB256 (cdw s 100) :: proofLen s :: proofPtr s ::
    Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S
  have short : args.length ≤ 9 := by unfold args; wroom
  obtain ⟨c,m,g,paid,st,sz,rm,_,check⟩ := manager (δ := 0) (n := 0) (G := G-18)
    (tag := Nat.toB256 4480) (S := args) fork room (by omega) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide) mgr (by omega) (by omega)
  have sr : Room m 960 (320+(320+(320+0))) := ⟨rm.wf,rm.free,by decide,by decide⟩
  have w := sameStorage s st
  obtain ⟨d,N,h,paid',st',sz',frame,_,lookup⟩ := row_lookup (pad := 0) (b := c) (G := g-71)
    (tag := Nat.toB256 4599) (S := Nat.toB256 4610 :: args) fork sr mgr.width
    (by rw [w]; exact mgr.era) (by rw [w]; exact mgr.epoch) (by omega) (by omega) (by decide)
    (by omega) (by decide) (by decide) (by wroom) (by omega)
  rw [w] at frame
  have space : Room N 1600 (digestSpace+0) :=
    ⟨frame.room.wf,frame.room.free,by decide,by decide⟩
  have same := st'.trans st
  obtain ⟨u,T,k,spent,state,final,wf,fp,keep,hash⟩ := digest (G := h-24) (tag := Nat.toB256 3203)
    (S := Nat.toB256 1408 :: Nat.toB256 4610 :: args) fork space (by omega)
    (mgr.same same) group (by wroom) (by omega)
  rw [sameStorage s same] at hash
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  rw [show G = G-18+18 by omega]
  fwalk 4
  fby rx_callRet rfl check
  rw [show g = g-71+71 by omega]
  fwalk 14
  fby rx_bs ?different
  case different =>
    have width := mgr.width
    onorm
    simp only [Nat.and_comm 340282366920938463463374607431768211455,
      Nat.and_comm 18446744073709551615, and128, and_64, Nat.reducePow] at group width diff ⊢
    omega
  fwalk 5
  fby rx_callRet rfl lookup
  rw [show h = h-24+24 by omega]
  fwalk 1
  fby rx_mloadN (i' := 1280) (n := 1600) (v := Nat.toB256 1408)
    rfl (by omega) (by decide) (by decide) frame.ptr (by wroom)
  fwalk 4
  fby rx_callRet rfl hash
  rw [show k = k-12+12 by omega]
  fwalk 5
  refine tail u T (k-12) (state.trans same) final wf fp ?_ ?_ ?_ (by omega)
  · exact (keep 1408 (by decide) (by decide)).trans frame.id
  · exact (keep 1440 (by decide) (by decide)).trans frame.material
  · exact (keep 1536 (by decide) (by decide)).trans frame.height

end Blanc.Lift.FlatSafeOwner.Live
