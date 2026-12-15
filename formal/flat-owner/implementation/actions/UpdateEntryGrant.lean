import FlatV.UpdateEntry
import FlatV.UpdateEntryDigest
import FlatV.RecoverEntryIssuer

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Authorize the grant with the existing issuer. The issuer fields
remain available to the following branch after the verifier returns. -/
theorem grant {empty : B256} (fork : CoveredFork s.benvStat.fork) (same : u.state = b.state)
    (room : Room M f 2048) (size : M.size = f) (al : f%32=0) (lo : 768 ≤ f) (hi : f ≤ 2000)
    (ptr : mword M 448 = Nat.toB256 576)
    (stamp : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (material : mword M 608 = Nat.toB256 (stored s b (cdw s 4)).material)
    (height : mword M 704 = Nat.toB256 (stored s b (cdw s 4)).height)
    (fresh : FreshRow s b (cdw s 4)) (enabled : Enabled s b (stored s b (cdw s 4)).id)
    (target : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (cap : (Edit.sliceLen s 260).toNat ≤ 32768)
    (accept : Approval s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
      0 (stored s b (cdw s 4)).height (Nat.toB256 (Edit.editHash s (words s b) 0))
      (Edit.slicePtr s 260) (Edit.sliceLen s 260))
    (stack : S.length ≤ 2) (gas : 3300000 ≤ G)
    (tail : ∀ c m g j, Preserves b c → G ≤ g+3200000 → Room m j 100000 →
      j ≤ m.size → m.size ≤ j+63 → m.size%32=0 → 768 ≤ j → j ≤ 40000 → (j+28)%32=0 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      Reaches prog s (St c (empty :: Nat.toB256 448 :: (args s ++ tag :: S)) m g) t_0d2f_c61 P) :
    Reaches prog s (St u (empty :: Nat.toB256 448 :: (args s ++ tag :: S)) M G) t_0d15_c61 P := by
  let input := empty :: Nat.toB256 448 :: (args s ++ tag :: S)
  have short : input.length ≤ 13 := by
    simp only [input,args,List.length_cons,List.length_append,List.length_nil]
    omega
  obtain ⟨mgr,eq⟩ := freshSame fresh same
  obtain ⟨v,N,h,cost,state,sz,wf,fp,keep,statement⟩ :=
    digest (M:=M) (G:=G-38) (tag:=Nat.toB256 3367) (role:=0) (δ:=0)
      (S:=Nat.toB256 576 :: Nat.toB256 3375 :: input) fork room (by omega) (by omega)
      (by omega) (by omega) al (by decide) mgr (by decide) target fields (by wroom) (by omega)
  rw [eq] at statement
  obtain ⟨c,m,g,j,pr,paid,r,inside,limit,a,lower,upper,align,preserve,verify⟩ :=
    approveIssuer (G:=h-20) (f:=f+1536) (tag:=Nat.toB256 3375) (S:=input)
      fork (state.trans same) (by omega) (by omega) sz (by omega) wf fp
      ((keep 576 (by decide) (by omega)).trans id)
      ((keep 608 (by decide) (by omega)).trans material)
      ((keep 704 (by decide) (by omega)).trans height)
      enabled cap accept (by omega) (by omega)
  have storedWords := keep.thenKeep preserve (by omega)
  have push := fork.rules_push0
  rw [show G = G-38+38 by omega]
  simp only [args,List.cons_append,List.nil_append]
  fwalk 2
  fby rx_mloadN (i':=448) (v:=Nat.toB256 576) rfl size al (by omega) ptr (by wroom)
  fwalk 8
  fby rx_callRet rfl statement
  rw [show h = h-20+20 by omega]
  unfold input
  simp only [args,List.cons_append,List.nil_append]
  fwalk 5
  fby rx_callRet rfl verify
  exact tail c m g j pr (by omega) r inside limit a lower upper align
    ((storedWords 448 (by decide) (by omega)).trans ptr)
    ((storedWords 480 (by decide) (by omega)).trans stamp)
    ((storedWords 576 (by decide) (by omega)).trans id)

end Blanc.Lift.FlatSafeOwner.Live.Update
