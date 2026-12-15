import FlatV.UpdatePossession
import FlatV.UpdateWriteManager
import FlatV.UpdateEnd

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b c : Devm} {M : Mem} {f G pad extra : Nat} {tag empty : B256}
    {S : List B256}

/-- The final manager may be the newly installed credential itself.
All storage and profile conditions are stated on the pre-approval world. -/
structure Place (s : Sevm) (b : Devm) (extra : Nat) : Prop where
  count : Edit.countAt (cdw s 36) (words s b) < 2^64
  factNZ : Edit.factHash 1 (stored s b (cdw s 4)).id ≠ 0
  stampNZ : ∀ v, Edit.HeadUpdate (cdw s 36) (keyWord s 68) (words s b) v →
    stamp s (cdw s 36) (keyWord s 68) (words s b) v (stored s b (cdw s 4)).stamp
      (Edit.factHash 1 (stored s b (cdw s 4)).id) extra ≠ 0
  survivor :
    (cdw s 324 = cdw s 36 ∧ (cdw s 228).testBit 0 = true ∧ Enabled s b (cdw s 68) ∧
      SafeProfile (cdw s 36) (words s b) (cdw s 68)) ∨
    (CanManage s b (cdw s 324) ∧ SafeOther s b (cdw s 36) (cdw s 324))

private theorem managerAfter {u v : Devm} {value : Nat} (pr : Preserves b c)
    (target : cdw s 36 < 2^128) (ok : Place s b extra)
    (head : Edit.HeadUpdate (cdw s 36) (keyWord s 68) (words s c) (words s v))
    (written : Edit.WrittenFields s v u (mapSlot (cdw s 36) 3) (keyWord s 68)
      value (Edit.epochAt (cdw s 36) (words s c)))
    (codes : ∀ a, u.getCode a = c.getCode a) :
    CanManage s u (cdw s 324) := by
  rcases ok.survivor with ⟨eq,bit,active,safe⟩ | ⟨mgr,sep⟩
  · rw [eq]
    refine targetManager head written codes target bit (active.preserved pr) ?_
    rw [pr.words_eq]
    exact safe
  exact otherManager head written codes (mgr.preserved pr) (sep.preserved pr)

theorem place (fork : CoveredFork s.benvStat.fork) (writable : s.isStatic=false)
    (pr : Preserves b c) (room : Room M f 100000) (size : M.size=f+pad)
    (hi : f≤76000) (af : (f+pad)%32=0) (small : pad<32) (lo : 768≤f)
    (ptr : mword M 448 = Nat.toB256 576)
    (prior : mword M 480 = Nat.toB256 (stored s b (cdw s 4)).stamp)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (lower : 260 ≤ s.data.length) (limit : s.data.length < 2^64)
    (target : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (ok : Place s b extra) (stack : S.length ≤ 2) (gas : 650000 ≤ G) :
    ∃ (u : Devm) (N : Mem) (g : Nat), G ≤ g+650000 ∧
      SFunc.RunExact prog s (St c (Nat.toB256 extra :: empty :: Nat.toB256 448 ::
        (args s ++ tag :: S)) M G) t_0f76_c15 (.returned (St u S N g)) := by
  let base := empty :: Nat.toB256 448 :: (args s ++ tag :: S)
  have short : base.length ≤ 13 := by
    simp only [base,args,List.length_cons,List.length_append,List.length_nil]; omega
  have alloc : Room M f (192+(128+(1344+managerSpace))) :=
    ⟨room.wf,room.free,room.low,by unfold managerSpace; omega⟩
  obtain ⟨m,h,cost,sz,rm,kept,key,read⟩ :=
    copy (G := G-41) (b := c) (pad := pad) (tag := Nat.toB256 3977)
      (S := Nat.toB256 (cdw s 36) :: Nat.toB256 4003 :: Nat.toB256 extra :: base)
      fork alloc (by omega) (by omega) (by omega) (by omega) af small lower limit fields
      (by wroom) (by omega)
  obtain ⟨D,k,feeFact,ds,rd,keep,commit⟩ :=
    fact (G := h-45) (b := c) (r := 1) (pad := pad) (tag := Nat.toB256 3997)
      (S := Nat.toB256 (stored s b (cdw s 4)).stamp :: Nat.toB256 f :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 4003 :: Nat.toB256 extra :: base)
      fork rm (by omega) (by omega) (by omega) (by omega) (by omega) small (by decide)
      ok.factNZ (by wroom) (by omega)
  have preserve := key.generic.transport keep room.low (Nat.le_refl _)
  obtain ⟨u,T,j,spent,ts,rt,codes,⟨v,head,written⟩,write⟩ :=
    install (G := k-15) (b := c) (pad := pad) (tag := Nat.toB256 4003)
      (j := Nat.toB256 extra) (S := base) (prior := (stored s b (cdw s 4)).stamp)
      (auth := Edit.factHash 1 (stored s b (cdw s 4)).id) (extra := extra)
      fork writable rd (by omega) (by omega) (by omega) (by omega) (by omega) small
      target room.low (by omega) preserve fields.generic (fun _ => cdw_lt ..)
      (by rw [pr.words_eq]; exact ok.count) (by rw [pr.words_eq]; exact ok.stampNZ)
      (by omega) (by omega)
  have mgr := managerAfter pr target ok head written codes
  obtain ⟨w,N,g,paid,done⟩ := finish (G := j-3) (pad := pad)
    (x := empty) (y := Nat.toB256 448) (tag := tag)
    fork rt (by omega) (by omega) (by omega) (by omega) (by omega) small mgr stack (by omega)
  refine ⟨w,N,g,by omega,?_⟩
  simp only [base,args,List.cons_append,List.nil_append] at read commit write done ⊢
  rw [show G = G-41+41 by omega]
  owalk 4
  refine rx_calldatasize (by wroom) ?_
  owalk 7
  rw [endArg limit]
  refine rx_callRet rfl read ?_
  rw [show h = h-45+45 by omega]
  owalk 4
  refine rx_mloadN (i' := 480) rfl sz (by omega) (by omega)
    ((kept 480 (by decide) (by omega)).trans prior) (by wroom) ?_
  ostep
  refine rx_mloadN (i' := 448) rfl sz (by omega) (by omega)
    ((kept 448 (by decide) (by omega)).trans ptr) (by wroom) ?_
  refine rx_mloadN (i' := 576) rfl sz (by omega) (by omega)
    ((kept 576 (by decide) (by omega)).trans id) (by wroom) ?_
  owalk 5
  refine rx_callRet rfl commit ?_
  rw [show k = k-15+15 by omega]
  owalk 3
  refine rx_callRet rfl write ?_
  rw [show j = j-3+3 by omega]
  owalk 2
  exact done

end Blanc.Lift.FlatSafeOwner.Live.Update
