import FlatV.RetireFront
import FlatV.RetireWrite
import FlatV.RetireVerify

/-! Successful execution of the pinned runtime at the retireGroup selector.
Derive both the storage result and the compiled checks. Interpretation
of the memory observations is separate from the execution proof. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem RowAt.lower {m : Mem} {base base' free p q : Nat} {r : RowData}
    (h : RowAt m base free p q r) (le : base' ≤ base) : RowAt m base' free p q r :=
  ⟨le.trans h.lo, h.hi, le.trans h.qlo, h.qhi, h.ptr, h.stamp, h.era, h.epoch, h.id, h.material, h.scope,
    h.start, h.height, h.rights⟩

/-- `retireGroup`'s body up to the verifier call: `_manager(signer)`, the deadline, the group test,
the signing row and the digest. -/
theorem untilVerify {survivor group signer f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (managerSpace + (24576+n))) (hs : signer < 2^128) (hg : group < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0d47_c93 (.returned d)) :
    Manager s b (Nat.toB256 signer) ∧ s.benvStat.time.toNat ≤ deadlineOf s ∧ deadlineOf s < 2^64 ∧
    signer / 2^64 ≠ group ∧ (s.data.length < 2^256 → (proofPtr s).toNat + (proofLen s).toNat < 2^256) ∧
    ∃ a m g x y f1 f2, a.state = b.state ∧ a.logs = b.logs ∧
      RowAt m f f1 x y (rowView s b signer) ∧ f1 ≤ f2 ∧ Room m f2 n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 5933 :: proofLen s :: proofPtr s :: Nat.toB256 0 ::
        Nat.toB256 (retireDigestWord s b signer group (deadlineOf s)) :: Nat.toB256 y :: Nat.toB256 3576 ::
        Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group :: Nat.toB256 signer :: tag :: S) m g)
        (SFunc.callNext 122 t_0df8_c93) (.done (.returned d)) := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 119) (by decide) rfl p
  have log0 := silentCall (k := 119) (by decide) rfl e
  obtain ⟨mgr,a0,m0,g0,f0,sa0,rfl,r0,l0,u0,k0⟩ := manager_check (n := 24576+n) fork hs
    ⟨room.wf,room.free,room.low,by have := room.high; unfold managerSpace at this; omega⟩ e
  clear e
  obtain ⟨now,dl,differ,span,a,m,g,x,y,f1,f2,sa,la,at1,l12,r2,p⟩ := beforeVerify fork r0 hs hg p
  rw [rowView_state sa0, retireDigestWord_state sa0] at *
  refine ⟨mgr,now,dl,differ,span,a,m,g,x,y,f1,f2,sa.trans sa0,la.trans log0,at1.lower l0,l12,r2,p⟩

/-- What the compiled checks of a successful `retireGroup` establish: the issuer is a manager before the
call, the block time is not after the signed deadline, the verifier accepted the digest for the issuer's
key (index 0), and the survivor is a manager after the write. -/
structure Checks (s : Sevm) (b d : Devm) : Prop where
  issuer : Manager s b (Nat.toB256 (cdw s 4))
  current : s.benvStat.time.toNat ≤ deadlineOf s
  deadline : deadlineOf s < 2^64
  /-- Entry 121's bound checks: the proof slice ends below 2^256 (for calldata shorter than 2^256). -/
  span : (s.data.length < 2^256 → (proofPtr s).toNat + (proofLen s).toNat < 2^256)
  proof : ∃ (row : Devm) (memory : Mem) (ptr : Nat), row.state = b.state ∧
    (∃ x f, RowAt memory 128 f x ptr (rowView s b (cdw s 4))) ∧
    Verified s row memory ptr (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)) 0
  survivor : Manager s d (Nat.toB256 (cdw s 100))

theorem retire_logged (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d ∧ Checks s b d ∧
      d.logs = b.logs ++ [groupRetiredLog s (cdw s 36) (epochOf s b (slotOf s b) + 1)] := by
  obtain ⟨b',g,M,t,rest,raw,left,right,llog,rlog,h1,h2,h3,h4,room,main⟩ := dispatch image fresh fork sel run
  have high : 128 + (managerSpace + (24576 + (verifySpace + (16384 + 0)))) < 2^256 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by unfold managerSpace verifySpace abiSpace entrySpace; omega) 128) room.high
  obtain ⟨mgr,now,dl,sep,span,a,m,g1,x,y,f1,f2,sa,la,at1,l12,r2,p⟩ :=
    untilVerify (n := verifySpace + (16384 + 0)) fork ⟨room.wf,room.free,room.low,high⟩ h1 h2 main
  rw [rowView_state left] at at1
  rw [retireDigestWord_state left] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 122) (by decide) rfl p
  have log2 := silentCall (k := 122) (by decide) rfl e
  obtain ⟨ver,a2,m2,g2,fe,st2,code2,rfl,r3,_,_⟩ := verifyRun fork at1.qlo (at1.qhi.trans l12) r2 e
  clear e
  obtain ⟨u,eff,code3,surv,du,logs⟩ := afterVerify fork r3 h2 h4 p
  have s2 : a2.getStor = b.getStor := st2.trans (fromState (sa.trans left))
  have so : sto a2 s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun s2) _)
  have hk : headKey s a2 (cdw s 36) = slotOf s b := by
    unfold slotOf headKey
    rw [so]
  rw [hk] at eff logs
  have ep : epochOf s a2 (slotOf s b) = epochOf s b (slotOf s b) := by
    unfold epochOf
    rw [so]
  refine ⟨⟨h1,h2,h4,sep,eff.transport s2 (fromState (du.symm.trans right.symm)),?_⟩,
    ⟨(Manager.state left _).mp mgr,now,dl,span,⟨_,m,y,sa.trans left,⟨x,f1,at1⟩,ver⟩,
      (Manager.state (right.trans du) _).mpr surv⟩,?_⟩
  · intro z hz
    have ea := getCode_of_state (sa.trans left) z
    rw [getCode_of_state (right.trans du), code3, code2 z (by rwa [ea])]
    exact ea
  · have l2 : a2.logs = a.logs := log2
    rw [rlog, logs, ep, Nat.add_comm 1, l2, la, llog]

theorem retire_checked (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d ∧ Checks s b d := by
  obtain ⟨effect,checks,_⟩ := retire_logged image fresh fork sel run
  exact ⟨effect,checks⟩

theorem retire_effect (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Exec 0 s b (.ok d)) : Retired s b d :=
  (retire_checked image fresh fork sel run).1

open FlatProxy
open OwnerEvm.Proxy (Runs)

theorem member_retire {raw : Devm} {g : Nat} {key : B256}
    (image : s.code = runtime key) (target : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = retireSelector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      Retired s b post ∧ Checks (initSevm (child body s b g)) b post ∧
      post.logs = b.logs ++ [groupRetiredLog s (cdw s 36) (epochOf s b (slotOf s b) + 1)] := by
  obtain ⟨post,exec,output,state,err,logs⟩ := forward (body := body) (ok := true) (raw := raw)
    image target fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨effect,checks,events⟩ := retire_logged (s := initSevm (child body s b g))
    (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  have same : raw.getStor = post.getStor := getStor_of_state state.symm
  have hst : (initDevm (child body s b g)).state = b.state := rfl
  have proof := checks.proof
  rw [rowView_state hst, retireDigestWord_state hst] at proof
  obtain ⟨r,mm,p,h,k,v⟩ := proof
  have e : Retired s b raw := ⟨effect.signer,effect.group,effect.survivor,effect.separate,
    by
      rcases effect.writes with ⟨h1,h2,h3,h4,h5,h6⟩
      exact ⟨h1,h2,h3,h4,h5,h6⟩,
    effect.code⟩
  refine ⟨post,exec,output,err,⟨e.signer,e.group,e.survivor,e.separate,e.writes.transport rfl same,
    fun x hx => (getCode_of_state state x).trans (e.code x hx)⟩,
    ⟨(Manager.state hst _).mp checks.issuer,checks.current,checks.deadline,checks.span,⟨r,mm,p,h.trans hst,k,v⟩,
      (Manager.state state _).mpr checks.survivor⟩,?_⟩
  rw [logs,events,initial,List.nil_append]
  rfl

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.retire_logged
#print axioms Blanc.Lift.FlatSafeOwner.retire_checked
#print axioms Blanc.Lift.FlatSafeOwner.retire_effect
#print axioms Blanc.Lift.FlatSafeOwner.member_retire
