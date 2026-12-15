import FlatV.RecoverEntryRoot
import FlatV.RecoverEntryCarry

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem approval {u : Devm} (fork : CoveredFork s.benvStat.fork) (pr : Preserves b u)
    (room : Room M (f+512) 2048) (sz : M.size=f+512+28)
    (al : (f+28)%32=0) (lo : 768 ≤ f) (hi : f ≤ 40000) (root : Reset.RootAt s M (f+320))
    (ptr : mword M 448 = Nat.toB256 576)
    (stamp : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (fresh : FreshRow s b (cdw s 4)) (enabled : Enabled s b (cdw s 100))
    (era : cdw s 36 < 2^64) (heir : cdw s 68 < 2^128)
    (cap : (Edit.sliceLen s 196).toNat ≤ 32768)
    (ok : Approval s b (cdw s 100) (cdw s 132) 0 0
      (Nat.toB256 (Reset.resetHash s (words s b) 1)) (Edit.slicePtr s 196) (Edit.sliceLen s 196))
    (stack : S.length ≤ 2) (gas : 3260000 ≤ G)
    (tail : ∀ c m g j, Preserves b c → G ≤ g+3160000 → Room m j 100000 →
      j ≤ m.size → m.size ≤ j+63 → m.size%32=0 → 768 ≤ j → j ≤ 76000 → (j+24)%32=0 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      Reaches prog s (St c (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0bfe_c93 P) :
    Reaches prog s (St u (Nat.toB256 (f+320) :: Nat.toB256 3070 ::
      Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0bea_c93 P := by
  let input := Nat.toB256 448 :: (Reset.args s ++ tag :: S)
  have short : input.length ≤ 12 := by
    simp only [input,Reset.args,List.length_cons,List.length_append,List.length_nil]
    omega
  have eq := pr.words_eq s
  have mgr : FreshRow s u (cdw s 4) := by
    refine ⟨fresh.width,?_,?_⟩
    · unfold stored; rw [eq]; exact fresh.era
    · unfold stored; rw [eq]; exact fresh.epoch
  obtain ⟨v,N,h,cost,state,size,wf,fp,keep,statement⟩ :=
    digest (M:=M) (G:=G-24) (tag:=Nat.toB256 3062) (role:=1) (δ:=28)
      (S:=Nat.toB256 (f+320) :: Nat.toB256 3070 :: input) fork room (by omega) (by omega)
      (by omega) (by omega) (by omega) (by decide) mgr (by decide) era heir (by wroom) (by omega)
  rw [eq] at statement
  have key := root.key.transport keep (by omega)
  obtain ⟨_,⟨c,m,g,j,qr,paid,r,lower,align,inside,a,limit,extra,rfl⟩,verify⟩ :=
    approve (G:=h-20) (k:=f+320) (f:=f+512+1440) (idx:=0) (depth:=0)
      (tag:=Nat.toB256 3070) (S:=input) fork state (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) wf fp key.id key.material key.height
      (enabled.preserved pr) (ok.preserved enabled pr) cap (by decide) (by decide)
      (by omega) (by omega)
  obtain ⟨_,_,_,_,held⟩ := verifier_frame (f:=f+512+1440) (n:=0)
    ⟨wf,fp,by omega,by unfold abiSpace; omega⟩ fork (_root_.Blanc.Lift.Init.Member.erase_exact verify)
  have storedWords := keep.thenKeep held (by omega)
  have push := fork.rules_push0
  rw [show G = G-24+24 by omega]
  simp only [Reset.args,List.cons_append,List.nil_append]
  fwalk 6
  fby rx_callRet rfl statement
  rw [show h = h-20+20 by omega]
  unfold input
  simp only [Reset.args,List.cons_append,List.nil_append]
  fwalk 5
  fby rx_callRet rfl verify
  exact tail c m g j (pr.trans qr) (by omega) r inside extra a (by omega) (by omega) (by omega)
    ((storedWords 448 (by decide) (by omega)).trans ptr)
    ((storedWords 480 (by decide) (by omega)).trans stamp)
    ((storedWords 576 (by decide) (by omega)).trans id)

end Blanc.Lift.FlatSafeOwner.Live.Recover
