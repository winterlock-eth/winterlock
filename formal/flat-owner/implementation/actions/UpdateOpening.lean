import FlatV.UpdateOpeningAllowed
import FlatV.UpdateOpeningLookup
import FlatV.UpdateEntry

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Look up the current issuer and an arbitrary target, then enforce the
rotation, management or scoped issuance branch before requesting a grant. -/
theorem opening (fork : CoveredFork s.benvStat.fork) (room : Room M 128 1152)
    (size : M.size=96) (issuer : FreshRow s b (cdw s 4)) (ht : cdw s 36 < 2^128)
    (allow : Edit.Allowed s b) (fits : Edit.Fits s 68) (stack : S.length ≤ 2) (gas : 90000 ≤ G)
    (tail : ∀ (c : Devm) (m : Mem) (g f : Nat), c.state = b.state → G ≤ g+90000 →
      (f=1408 ∨ f=1728) → m.size=f → Room m f 2048 →
      mword m 448 = Nat.toB256 576 →
      mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      mword m 608 = Nat.toB256 (stored s b (cdw s 4)).material →
      mword m 704 = Nat.toB256 (stored s b (cdw s 4)).height →
      Reaches prog s (St c ((Nat.toB256 (Edit.lookup s b 36).stamp =? 0) :: Nat.toB256 448 ::
        (args s ++ tag :: S)) m g) t_0d15_c61 P) :
    Reaches prog s (St b (args s ++ tag :: S) M G) t_0ce6_c61 P := by
  let base := args s ++ tag :: S
  have short : base.length ≤ 11 := by simp only [base,args,List.length_append,List.length_cons,List.length_nil]; omega
  have free : Room M 128 (320+(320+(320+(320+(320+(320+2048)))))) :=
    ⟨room.wf,room.free,by decide,by decide⟩
  obtain ⟨c,m,h,left,state,ms,frame,_,source⟩ := row_lookup
    (n := 320+(320+(320+2048))) (pad := 0) (tag := Nat.toB256 3312) (G := G-20)
    (S := Nat.toB256 0 :: base) fork free issuer.width issuer.era issuer.epoch
    (by omega) (by omega) (by decide) (by omega) (by decide) (by decide) (by wroom) (by omega)
  obtain ⟨u,n,j,i,paid,st,choice,sz,row,keep,target⟩ := targetLookup (b := c) (G := h-25)
    (tag := Nat.toB256 3324) (S := Nat.toB256 0 :: Nat.toB256 448 :: base)
    fork frame.room (by omega) ht (by wroom) (by omega)
  have eq : words s c = words s b := funext (sto_of_stor (congrFun (fromState state)) s.currentTarget)
  rw [eq] at row
  have ptr : mword n 448 = Nat.toB256 576 := (keep 448 (by decide) (by decide)).trans frame.ptr
  have aligned : n.size % 32 = 0 := by omega
  obtain ⟨_,⟨g,budget,rfl⟩,permit⟩ := allowed (b := u) (G := j-62) (tag := Nat.toB256 3349)
    (S := (Nat.toB256 (Edit.lookup s b 36).stamp =? 0) :: Nat.toB256 448 :: base)
    fork (by omega) aligned (by wroom) issuer ht
    ((keep 736 (by decide) (by decide)).trans frame.rights)
    ((keep 640 (by decide) (by decide)).trans frame.scope) allow fits (by omega)
  have push := fork.rules_push0
  simp only [base,args,List.cons_append,List.nil_append] at source target permit ⊢
  rw [show G = G-20+20 by omega]
  fwalk 5
  fby rx_callRet rfl source
  rw [show h = h-25+25 by omega]
  fwalk 7
  fby rx_callRet rfl target
  rw [show j = j-62+62 by omega]
  fwalk 3
  fby rx_mloadN (i' := i+32) (v := Nat.toB256 (Edit.lookup s b 36).stamp)
    (by onorm; omega) rfl aligned (by omega) row.stamp (by wroom)
  fwalk 1
  fby rx_mloadN (i' := 448) rfl rfl aligned (by omega) ptr (by wroom)
  fwalk 13
  fby rx_callRet rfl permit
  refine tail _ _ _ (i+320) (st.trans state) (by omega) (by omega) sz row.room ptr ?_ ?_ ?_ ?_
  · exact (keep 480 (by decide) (by decide)).trans frame.stamp
  · exact (keep 576 (by decide) (by decide)).trans frame.id
  · exact (keep 608 (by decide) (by decide)).trans frame.material
  · exact (keep 704 (by decide) (by decide)).trans frame.height

end Blanc.Lift.FlatSafeOwner.Live.Update
