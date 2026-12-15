import FlatV.UpdateEntryDigest
import FlatV.UpdateEntry
import FlatV.UpdateCopy
import FlatV.UpdateFact
import FlatV.RecoverEntryCarry

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u : Devm} {M : Mem} {f G n : Nat} {tag empty issuer : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Verify a reusable candidate after the issuer's grant and bind that
verification as a second fact. The two approvals share the pre-edit storage. -/
theorem possession (fork : CoveredFork s.benvStat.fork) (pr : Preserves b u)
    (room : Room M f n) (size : M.size=f+28) (upper : f≤40500) (af : (f+28)%32=0)
    (lower : 260 ≤ s.data.length) (limit : s.data.length < 2^64)
    (fresh : FreshRow s b (cdw s 4)) (target : cdw s 36 < 2^128)
    (fields : Edit.Fits s 68) (depth : cdw s 196 = 0)
    (enabled : Enabled s b (cdw s 68)) (cap : (Edit.sliceLen s 292).toNat ≤ 32768)
    (accept : Approval s b (cdw s 68) (cdw s 100) 0 0
      (Nat.toB256 (Edit.editHash s (words s b) 1)) (Edit.slicePtr s 292) (Edit.sliceLen s 292))
    (nz : Edit.factHash 2 (cdw s 68) ≠ 0) (stack : S.length ≤ 2) (gas : 3300000 ≤ G)
    (tail : ∀ c m g j, Preserves b c → G ≤ g+3200000 → Room m j 100000 →
      m.size=j+24 → f ≤ j → j ≤ 76000 → (j+24)%32=0 → Keeps M m f →
      Reaches prog s (St c (Nat.toB256 (Edit.factHash 2 (cdw s 68)) :: empty :: issuer ::
        (args s ++ tag :: S)) m g) t_1030_c16 P) :
    Reaches prog s (St u (Nat.toB256 0 :: empty :: issuer :: (args s ++ tag :: S)) M G) t_0fbf_c65 P := by
  let base := Nat.toB256 0 :: empty :: issuer :: (args s ++ tag :: S)
  have short : base.length ≤ 14 := by
    simp only [base,args,List.length_cons,List.length_append,List.length_nil]; omega
  have low := room.low
  have alloc : Room M f (192+2048) := ⟨room.wf,room.free,low,by omega⟩
  obtain ⟨N,h,readFee,sn,rn,keep,key,read⟩ := copy (pad := 28) (u := 2048) (b := u)
    (G := G-37) (tag := Nat.toB256 4048) (S := Nat.toB256 4069 :: base)
    fork alloc (by omega) (by omega) (by omega) (by omega) af (by decide)
    lower limit fields (by wroom) (by omega)
  have eq := pr.words_eq s
  have mgr : FreshRow s u (cdw s 4) := by
    refine ⟨fresh.width,?_,?_⟩
    · unfold stored; rw [eq]; exact fresh.era
    · unfold stored; rw [eq]; exact fresh.epoch
  obtain ⟨v,T,j,digestFee,state,ts,wf,fp,retain,statement⟩ :=
    digest (M := N) (G := h-27) (tag := Nat.toB256 4061) (role := 1) (δ := 28)
      (S := Nat.toB256 f :: Nat.toB256 4069 :: base) fork rn (by omega) (by omega)
      (by omega) (by omega) (by omega) (by decide) mgr (by decide) target fields (by wroom) (by omega)
  rw [eq] at statement
  have height : mword N (f+128) = Nat.toB256 0 := by
    rw [←depth]
    exact key.depth
  obtain ⟨_,⟨c,m,g,q,preserved,paid,r,after,align,inside,a,capM,extra,rfl⟩,verify⟩ :=
    approve (G := j-20) (k := f) (f := f+192+1536) (idx := 0) (tag := Nat.toB256 4069)
      (S := base) fork state low (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) wf fp
      ((retain f low (by omega)).trans key.id)
      ((retain (f+32) (by omega) (by omega)).trans key.material)
      ((retain (f+128) (by omega) (by omega)).trans height)
      (enabled.preserved pr) (accept.preserved enabled pr) cap (by decide) (by decide)
      (by omega) (by omega)
  obtain ⟨_,_,_,_,unchanged⟩ := verifier_frame (f := f+192+1536) (n := 0)
    ⟨wf,fp,by omega,by unfold abiSpace; omega⟩ fork (_root_.Blanc.Lift.Init.Member.erase_exact verify)
  obtain ⟨W,l,cost,sw,rw',preserve,commit⟩ :=
    fact (b := c) (G := g-24) (r := 2) (n := 100000) (pad := 24) (tag := Nat.toB256 4081)
      (S := base) fork ⟨r.wf,r.free,r.low,by omega⟩ (by omega) extra a (by omega) (by omega)
      (by decide) (by decide) nz (by omega) (by omega)
  have prior := ((keep.thenKeep retain (by omega)).thenKeep unchanged (by omega)).thenKeep preserve (by omega)
  have push := fork.rules_push0
  simp only [base,args,List.cons_append,List.nil_append] at read statement verify commit ⊢
  rw [show G = G-37+37 by omega]
  fwalk 2
  fby rx_calldatasize (by wroom)
  fwalk 7
  rw [endArg limit]
  fby rx_callRet rfl read
  rw [show h = h-27+27 by omega]
  fwalk 7
  fby rx_callRet rfl statement
  rw [show j = j-20+20 by omega]
  fwalk 5
  fby rx_callRet rfl verify
  rw [show g = g-24+24 by omega]
  fwalk 6
  rw [show Sevm.dataWord s (Nat.toB256 68) = Nat.toB256 (cdw s 68) by onorm]
  fby rx_callRet rfl commit
  rw [show l = l-17+17 by omega]
  fwalk 4
  fby rx_jump (j := 16) (g := t_1030_c16) rfl
  exact tail c W (l-17) (q+128) (pr.trans preserved) (by omega) rw' sw
    (by omega) (by omega) (by omega) prior

end Blanc.Lift.FlatSafeOwner.Live.Update
