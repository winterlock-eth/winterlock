import FlatV.ResetPath
import FlatV.ResetFacts
import FlatV.ResetBegin
import FlatV.ResetFinal

/-! Successful execution of the pinned runtime at the reset selector. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {s : Sevm} {b d : Devm}

/-- The writes of a successful reset. `o` is the state the two verifier calls leave: the entry's
storage and logs, every nonempty code kept. `c` is the state after `_begin`'s writes and events,
`u` the state after `_install` of the successor's root key in `next.row`. -/
def Applied (s : Sevm) (b d : Devm) : Prop :=
  ∃ o c u, o.getStor = b.getStor ∧ (∀ z, (b.getCode z).toList ≠ [] → o.getCode z = b.getCode z) ∧
    sto c s.currentTarget = beginWords s (sto b s.currentTarget) ∧
    c.logs = b.logs ++ beginEvents s ∧ (∀ z, c.getCode z = o.getCode z) ∧
    Installed s c u (cdw s 68) (rootFields s) (historyOf s o (cdw s 4)) (rowView s b (cdw s 4)).stamp
      (factHash 3 (rowView s b (cdw s 4)).id) (factHash 4 (cdw s 100)) ∧
    d.state = u.state ∧ d.logs = u.logs

theorem reset (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Authorized s b ∧ factHash 3 (rowView s b (cdw s 4)).id ≠ 0 ∧ factHash 4 (cdw s 100) ≠ 0 ∧
      Applied s b d ∧ Manager s d (Nat.toB256 (cdw s 68)) := by
  obtain ⟨auth,o,m,g,f,fb,f1,x,y,t,rest,raw,so,co,lo,sd,ld,at1,lb,le,room,p⟩ := path image fresh fork sel run
  have high : f + (factsSpace + (beginSpace + (managerSpace + 0))) < 2^256 := by
    have := room.high
    unfold tailSpace at this
    unfold factsSpace beginSpace installSpace advanceSpace managerSpace
    omega
  obtain ⟨nz3,nz4,era,row,a,m1,g1,fe1,sa,la,r1,l1,u1,k1,plan,p⟩ :=
    facts (n := beginSpace + (managerSpace + 0)) fork auth.signer at1 lb le
      ⟨room.wf,room.free,room.low,high⟩ p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 187) (by decide) rfl p
  obtain ⟨c,u,m2,g2,fe2,sc,lc,cc,inst,rfl,r2,l2,u2,k2⟩ :=
    beginRun (n := managerSpace + 0) fork r1 plan room.low (by omega) era row e
  clear e
  obtain ⟨_,mgr,a3,m3,g3,sa3,la3,rfl⟩ := finish fork r2 p
  have qa : a.state = o.state := sa
  refine ⟨auth,nz3,nz4,⟨o,c,u,so,co,?_,?_,?_,?_,sd.trans sa3,ld.trans la3⟩,
    (Manager.state (sd.trans sa3) _).mpr mgr⟩
  · rw [sc, sto_state qa, funext (sto_of_stor (congrFun so) s.currentTarget)]
  · rw [lc, la, lo]
  · intro z
    rw [cc, getCode_of_state qa]
  · exact inst

/-- After a successful reset the successor row `next.row` holds a manager. -/
theorem final_manager (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) : cdw s 68 < 2^128 ∧ Manager s d (Nat.toB256 (cdw s 68)) := by
  obtain ⟨auth,_,_,_,manager⟩ := reset image fresh fork sel run
  exact ⟨auth.row,manager⟩

/-- The compiled reset path enforces the finite era rule (over the effective era) with no
assumptions about the releasing credential or the behavior of either verifier. -/
theorem bounded_step (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    Flat.Reconcile.Bounded.Step (eraWord (sto b s.currentTarget)) (cdw s 36) :=
  (path image fresh fork sel run).1.guarded.step

end Blanc.Lift.FlatSafeOwner.Reset
