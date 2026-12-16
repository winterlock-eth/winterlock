import FlatV.EditJoin
import FlatV.EditDeleteGuard
import FlatV.EditSurvivor

/-! The body of `edit` (entry 87) from its first instruction to the return: both branches. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The removing branch (`next.profile == 0`). `o` is the state after the grant verifier (entry
storage, nonempty code kept); `_advance` reads its head and plan there. -/
structure Removed (s : Sevm) (b o d : Devm) : Prop where
  occupied : (lookup s b 36).stamp ≠ 0
  noProof : sliceLen s 292 = 0
  fits : Fits s 68
  hash : Hk (editKeyBytes s) = Hk (List.replicate 192 0)
  alike : Alike o b
  change : ∃ c v w, Advanced s o (sto c s.currentTarget) ∧ newCount s o < 2^64 ∧
    RowWords s c v (cdw s 36) (fun _ => 0) 0 0 0 ∧ DateClear s v w (cdw s 36) ∧ RootMark s w d (cdw s 36)
  logs : d.logs = b.logs ++ [deletedLog s]

/-- The installing branch (`next.profile != 0`). `o` is the state `_install` starts from (after both
verifier calls: entry storage, nonempty code kept). -/
structure Applied (s : Sevm) (b o d : Devm) : Prop where
  valid : ∃ checked, Alike checked b ∧ ValidEnrollment s checked 68
  height : keyWord s 68 128 < 2^8
  possession : if keyWord s 68 128 = 0 then Possession s b ∧ factHash 2 (keyWord s 68 0) ≠ 0
    else sliceLen s 292 = 0
  fits : Fits s 68
  authority : factHash 1 (lookup s b 4).id ≠ 0
  alike : Alike o b
  logs : o.logs = b.logs
  install : Installed s o d (cdw s 36) (keyWord s 68) (historyOf s o (cdw s 4)) (lookup s b 4).stamp
    (factHash 1 (lookup s b 4).id) (acceptance s)

theorem Installed.transport {o u e : Devm} {target oldRoot prior authority acc : Nat} {fields : Nat → Nat}
    (h : Installed s o u target fields oldRoot prior authority acc) (st : e.state = u.state)
    (lg : e.logs = u.logs) : Installed s o e target fields oldRoot prior authority acc := by
  obtain ⟨c,v,w,hu,wr,nz,rows,root,date,logs,code,ccode⟩ := h
  refine ⟨c,v,w,hu,wr,nz,rows,root,?_,?_,?_,ccode⟩
  · obtain ⟨r1,r2,r3⟩ := date
    exact ⟨by rw [sto_state st]; exact r1, r2, fun j hj => by rw [sto_state st]; exact r3 j hj⟩
  · rw [lg]
    exact logs
  · intro x
    rw [← code x]
    unfold Devm.getCode Devm.getAcct
    rw [st]

theorem RootMark.transport {v u e : Devm} {target : Nat} (h : RootMark s v u target) (st : e.state = u.state) :
    RootMark s v e target := by
  obtain ⟨r1,r2⟩ := h
  exact ⟨by rw [sto_state st]; exact r1, fun j hj => by rw [sto_state st]; exact r2 j hj⟩

def editSpace := 16384 + (editDigestSpace + (verifySpace + (1344 + (192 + (editDigestSpace + (verifySpace +
  (128 + (joinSpace + (deleteSpace + managerSpace)))))))))

theorem reach (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (hsur : cdw s 324 < 2^128) (room : Room M f editSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_108a_c87 (.returned d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧ Allowed s b ∧ Answer s b ∧
    Survivor s d ∧ (cdw s 68 = 0 → ∃ o, Removed s b o d) ∧ (cdw s 68 ≠ 0 → ∃ o, Applied s b o d) ∧
    (∀ z, (b.getCode z).toList ≠ [] → d.getCode z = b.getCode z) ∧
    (s.data.length < 2^256 → (grantPtr s).toNat + (grantLen s).toNat < 2^256) := by
  unfold editSpace at room
  obtain ⟨now,dl,gspan,allowed,answer,a,m,g,x,y,f1,fe,al,la,at1,l1,r1,p⟩ := untilBranch fork room hs ht run
  have low := room.low
  by_cases zero : cdw s 68 = 0
  · obtain ⟨he,noProof,hash,fits,c,v,w,e,m2,g2,fe2,adv,cnt,rows,date,root,logs,code,r2,_,q⟩ :=
      deletePath (n := managerSpace + 0) fork (roomLess r1 (by omega)) ht zero p
    obtain ⟨surv,a3,m3,g3,sa3,la3,rfl⟩ := finishManager fork hsur r2 q
    have occ : (lookup s b 36).stamp ≠ 0 := by
      intro z
      rw [ite_eq_left z] at he
      exact absurd he (by decide)
    refine ⟨now, dl, allowed, answer, (Survivor.state (a := St a3 S m3 g3) sa3).mpr surv, fun _ => ⟨a, ?_⟩,
      fun nz => (nz zero).elim, fun z hz => ?_, gspan⟩
    · refine ⟨occ, noProof, fits, hash, al, ⟨c, v, w, adv, cnt, rows, date, root.transport sa3⟩, ?_⟩
      show a3.logs = _
      rw [la3, logs, la]
    · rw [← al.code z hz, ← code z, ← getCode_of_state sa3 z]
      rfl
  · obtain ⟨valid,height,possession,c,m2,g2,fe2,alc,lc,r2,l2,k2,q⟩ :=
      untilJoin (n := joinSpace + (deleteSpace + managerSpace)) fork r1 hs ht zero al p
    have row := (at1.keep low (fun i a h => k2 i a (by omega))).widen le_rfl (by omega : f1 ≤ fe2)
    obtain ⟨fits,auth,o,u,m3,g3,fe3,so,lo,inst,r3,_,q⟩ := installPath fork r2 ht row low q
    obtain ⟨surv,a4,m4,g4,sa4,la4,rfl⟩ := finishManager (n := 0) fork hsur (roomLess r3 (by omega)) q
    have alo : Alike o b := alc.trans (Alike.of_state so)
    refine ⟨now, dl, allowed, answer, (Survivor.state (a := St a4 S m4 g4) sa4).mpr surv, fun z => (zero z).elim,
      fun _ => ⟨o, ?_⟩, fun z hz => ?_, gspan⟩
    · refine ⟨⟨a, al, valid⟩, height, possession, fits, auth, alo, by rw [lo, lc, la], ?_⟩
      rw [historyOf_state so]
      exact inst.transport sa4 la4
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, ucode, _⟩ := inst
      rw [← alo.code z hz, ← ucode z, ← getCode_of_state sa4 z]
      rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.reach
