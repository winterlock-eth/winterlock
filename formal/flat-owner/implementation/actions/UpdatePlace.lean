import FlatV.UpdatePossession
import FlatV.UpdateWriteManager
import FlatV.UpdateEnd

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b c : Devm} {M : Mem} {f G pad extra : Nat} {tag empty : B256}
    {S : List B256}

/-- The approved issuer supplies the predecessor for the new history
commitment, including when replacing its own row. -/
private theorem loadRoot {n : Nat} {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork)
    (signer : cdw s 4 < 2^128) (space : Room M (f+192) n)
    (sz : M.size=f+192+pad) (af : (f+pad)%32=0)
    (stack : S.length ≤ 2) (gas : 2500 ≤ G)
    (tail : ∀ (c : Devm) (m : Mem) g, c.state = b.state → m.size=M.size → Room m (f+192) n →
      Keeps M m (f+192) → G ≤ g+2500 →
      Reaches prog s (St c (Nat.toB256 (words s b (mapSlot (cdw s 4) 7)) :: Nat.toB256 32 ::
        Nat.toB256 f :: Nat.toB256 (cdw s 36) :: Nat.toB256 4224 :: Nat.toB256 extra :: empty ::
        Nat.toB256 448 :: (args s ++ tag :: S)) m g)
        (tailAt 18 t_1043_c16) P) :
    Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 (cdw s 36) :: Nat.toB256 4224 ::
      Nat.toB256 extra :: empty :: Nat.toB256 448 :: (args s ++ tag :: S)) M G) t_1043_c16 P := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size%32=0 := by omega
  simp only [args,List.cons_append,List.nil_append]
  fpay 150
  fwalk 7
  onorm
  rw [and128,Nat.mod_eq_of_lt signer]
  scratch0 aligned, lo
  fwalk 4
  scratch32 aligned, lo
  fwalk 3
  scratchK aligned, lo, cdw s 4, 7
  refine Reaches.sload fork (by omega) (by wroom) fun h _ _ => ?_
  obtain ⟨len,sp,keep⟩ := scratchFrame (u:=Nat.toB256 (cdw s 4)) (v:=Nat.toB256 7) space lo
  have ready := tail _ _ h (loadedState s b (Nat.toB256 (mapSlot (cdw s 4) 7))) len sp keep (by omega)
  rw [getStorVal_eq_sto]
  exact ready

/-- The final manager may be the newly installed credential itself.
All storage and profile conditions are stated on the pre-approval world. -/
structure Place (s : Sevm) (b : Devm) (extra : Nat) : Prop where
  count : Edit.countAt (cdw s 36) (words s b) < 2^64
  factNZ : Edit.factHash 1 (stored s b (cdw s 4)).id ≠ 0
  stampNZ : ∀ v, Edit.HeadUpdate (cdw s 36) (keyWord s 68) (words s b) v →
    stamp s (cdw s 36) (keyWord s 68) (words s b) v (stored s b (cdw s 4)).stamp
      (Edit.factHash 1 (stored s b (cdw s 4)).id) extra ≠ 0
  dateNZ : ∀ v, Edit.HeadUpdate (cdw s 36) (keyWord s 68) (words s b) v →
    Edit.dateHash (words s b (mapSlot (cdw s 4) 7))
      (stamp s (cdw s 36) (keyWord s 68) (words s b) v (stored s b (cdw s 4)).stamp
        (Edit.factHash 1 (stored s b (cdw s 4)).id) extra) s.benvStat.number ≠ 0
  survivor :
    (cdw s 324 = cdw s 36 ∧ (cdw s 228).testBit 0 = true ∧ Enabled s b (cdw s 68) ∧
      SafeProfile (cdw s 36) (words s b) (cdw s 68)) ∨
    (CanManage s b (cdw s 324) ∧ SafeOther s b (cdw s 36) (cdw s 324))

private theorem managerAfter {u v : Devm} {value oldRoot : Nat} (pr : Preserves b c)
    (target : cdw s 36 < 2^128) (ok : Place s b extra)
    (head : Edit.HeadUpdate (cdw s 36) (keyWord s 68) (words s c) (words s v))
    (written : Edit.DatedFields s v u (cdw s 36) (keyWord s 68)
      value (Edit.epochAt (cdw s 36) (words s c)) oldRoot)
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
    (issuer : cdw s 4 < 2^128) (target : cdw s 36 < 2^128) (fields : Edit.Fits s 68)
    (ok : Place s b extra) (stack : S.length ≤ 2) (gas : 650000 ≤ G) :
    ∃ (u : Devm) (N : Mem) (g : Nat), G ≤ g+650000 ∧
      SFunc.RunExact prog s (St c (Nat.toB256 extra :: empty :: Nat.toB256 448 ::
        (args s ++ tag :: S)) M G) t_1030_c16 (.returned (St u S N g)) := by
  let base := empty :: Nat.toB256 448 :: (args s ++ tag :: S)
  have short : base.length ≤ 13 := by
    simp only [base,args,List.length_cons,List.length_append,List.length_nil]; omega
  have alloc : Room M f (192+(128+(1504+managerSpace))) :=
    ⟨room.wf,room.free,room.low,by unfold managerSpace; omega⟩
  obtain ⟨m,h,cost,sz,rm,kept,key,read⟩ :=
    copy (G := G-41) (b := c) (pad := pad) (tag := Nat.toB256 4163)
      (S := Nat.toB256 (cdw s 36) :: Nat.toB256 4224 :: Nat.toB256 extra :: base)
      fork alloc (by omega) (by omega) (by omega) (by omega) af small lower limit fields
      (by wroom) (by omega)
  let done := fun o => ∃ (u : Devm) (N : Mem) (g : Nat),
    G ≤ g+650000 ∧ o = Outcome.returned (St u S N g)
  suffices Reaches prog s (St c (Nat.toB256 extra :: base) M G) t_1030_c16 done by
    obtain ⟨_,⟨u,N,g,paid,rfl⟩,run⟩ := this
    exact ⟨u,N,g,paid,run⟩
  refine Reaches.back (X:=St c (Nat.toB256 f :: Nat.toB256 (cdw s 36) ::
    Nat.toB256 4224 :: Nat.toB256 extra :: base) m h) (g:=t_1043_c16) ?_ ?_
  · intro o run
    simp only [base,args,List.cons_append,List.nil_append] at read ⊢
    rw [show G = G-41+41 by omega]
    owalk 4
    refine rx_calldatasize (by wroom) ?_
    owalk 7
    rw [endArg limit]
    exact rx_callRet rfl read run
  refine loadRoot fork issuer rm sz af stack (by omega) ?_
  intro c' m' h' same len sp framed paid
  have pr' := pr.trans (Preserves.before (u:=c') (v:=c') ⟨fun _ => rfl,fun _ _ => rfl⟩ same)
  let root := words s b (mapSlot (cdw s 4) 7)
  have old : words s c (mapSlot (cdw s 4) 7) = root := by rw [pr.words_eq]
  rw [old]
  have kept := kept.thenKeep framed (by omega)
  have sz := len.trans sz
  obtain ⟨D,k,feeFact,ds,rd,keep,commit⟩ :=
    fact (G := h'-44) (b := c') (r := 1) (pad := pad) (tag := Nat.toB256 4218)
      (S := Nat.toB256 (stored s b (cdw s 4)).stamp :: Nat.toB256 root ::
        Nat.toB256 f :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 4224 :: Nat.toB256 extra :: base)
      fork sp (by omega) (by omega) (by omega) (by omega) (by omega) small (by decide)
      ok.factNZ (by wroom) (by omega)
  have preserve := key.generic.transport (framed.thenKeep keep (by omega)) room.low (Nat.le_refl _)
  obtain ⟨u,T,j,spent,ts,rt,codes,⟨v,head,written⟩,write⟩ :=
    install (G := k-15) (b := c') (oldRoot := root) (pad := pad) (tag := Nat.toB256 4224)
      (j := Nat.toB256 extra) (S := base) (prior := (stored s b (cdw s 4)).stamp)
      (auth := Edit.factHash 1 (stored s b (cdw s 4)).id) (extra := extra)
      fork writable rd (by omega) (by omega) (by omega) (by omega) (by omega) small
      target room.low (by omega) preserve fields.generic (fun _ => cdw_lt ..)
      (by rw [pr'.words_eq]; exact ok.count) (by rw [pr'.words_eq]; exact ok.stampNZ)
      (by rw [pr'.words_eq]; exact ok.dateNZ)
      (by omega) (by omega)
  have mgr := managerAfter pr' target ok head written codes
  obtain ⟨w,N,g,paid,done⟩ := finish (G := j-3) (pad := pad)
    (x := empty) (y := Nat.toB256 448) (tag := tag)
    fork rt (by omega) (by omega) (by omega) (by omega) (by omega) small mgr stack (by omega)
  refine ⟨_,⟨w,N,g,by omega,rfl⟩,?_⟩
  simp only [base,args,List.cons_append,List.nil_append] at commit write done ⊢
  rw [show h'=h'-44+44 by omega]
  owalk 3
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
