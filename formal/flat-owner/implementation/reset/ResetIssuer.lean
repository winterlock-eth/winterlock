import FlatV.ResetFront

/-! `reset` from its first instruction to the era check: both deadlines (`_current`
twice: release first, then acceptance), the issuer row `rowAt(signer)` and, unless its
rights are exactly RECOVER, `_manager(signer)`. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The rights `rowAt` can return fit a byte. -/
theorem rights_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).rights < 256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;>
    simp only [blank, genesisData, loadData, Nat.reducePow] <;> omega

/-- The issuer may release: its row's rights are exactly RECOVER, or it is a manager. -/
def Power (s : Sevm) (b : Devm) :=
  (rowView s b (cdw s 4)).rights = 32 ∨ Manager s b (Nat.toB256 (cdw s 4))

theorem Power.state {a : Devm} (h : a.state = b.state) : Power s a ↔ Power s b := by
  unfold Power
  rw [rowView_state h, Manager.state h]

/-- The memory the issuer step uses: the row and the manager check. -/
def issuerSpace : Nat := 8192 + managerSpace

theorem issuer {f n : Nat} (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (room : Room M f (issuerSpace + n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) ::
      Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0682_c109 (.done (.returned d))) :
    s.benvStat.time.toNat ≤ releaseDeadline s ∧ releaseDeadline s < 2^64 ∧
    s.benvStat.time.toNat ≤ acceptDeadline s ∧ acceptDeadline s < 2^64 ∧ Power s b ∧
    ∃ a m g x y f1 fe, a.state = b.state ∧ a.logs = b.logs ∧
      RowAt m f f1 x y (rowView s b (cdw s 4)) ∧ f1 ≤ fe ∧ fe ≤ f + issuerSpace ∧ Room m fe n ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 x :: Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) ::
        Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g) t_06c8_c109 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold issuerSpace managerSpace at hi
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,dl1⟩ := deadlineArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 168) (by decide) rfl p
  obtain ⟨_,rfl,now1⟩ := currentRun e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
  onorm at e
  obtain ⟨_,rfl,dl2⟩ := deadlineArg e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 168) (by decide) rfl p
  obtain ⟨_,rfl,now2⟩ := currentRun e
  clear e
  rw [Nat.mod_eq_of_lt dl1] at now1
  rw [Nat.mod_eq_of_lt dl2] at now2
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 100) (by decide) rfl p
  obtain ⟨a1,m1,_,x,y,f1,sa1,rfl,at1,r1,l1,u1,k1⟩ := rowLookup (n := managerSpace+n) fork
    ⟨wf,fp,lo,by unfold managerSpace; omega⟩ hs e
  have log1 := silentCall (k := 100) (by decide) rfl e
  clear e
  have pt := at1.ptr
  have rt := at1.rights
  unfold mword at pt rt
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  have hi1 := r1.high
  unfold managerSpace at hi1
  have xh := at1.hi
  have yh := at1.qhi
  have rl := rights_lt s b (cdw s 4)
  rw [Nat.add_comm y 160] at rt
  ow at p
  mnorm [pt, rt] at p
  have k0 : Keeps m1 ((m1.extend x 32).extend (160+y) 32) f1 := by
    intro i a h
    unfold mword
    mem_simp
  have r0 : Room ((m1.extend x 32).extend (160+y) 32) f1 (8192+(768+n)) :=
    ⟨by mem_disch,by mem_simp; exact fp1,lo1,by omega⟩
  rcases ric_branch p with ⟨eq,_,p⟩ | ⟨eq,_,p⟩
  · -- not RECOVER: `_manager(signer)`
    ow at p
    obtain ⟨_,_,e,p⟩ := Edit.call (k := 119) (by decide) rfl p
    have log2 := silentCall (k := 119) (by decide) rfl e
    obtain ⟨mgr,a2,m2,g2,f2,sa2,rfl,r2,l2,u2,k2⟩ := manager_check (n := n) fork hs r0 e
    clear e
    rw [Manager.state sa1] at mgr
    refine ⟨now1,dl1,now2,dl2,.inr mgr,a2,m2,_,x,y,f1,f2,sa2.trans sa1,log2.trans log1,
      at1.keep lo (k0.thenKeep k2 le_rfl),l2,by unfold issuerSpace managerSpace at *; omega,r2,p⟩
  · onorm at eq
    have recov : (rowView s b (cdw s 4)).rights = 32 := by
      rw [Nat.and_comm, and_8] at eq
      omega
    refine ⟨now1,dl1,now2,dl2,.inl recov,a1,_,_,x,y,f1,f1,sa1,log1,at1.keep lo k0,le_rfl,
      by unfold issuerSpace managerSpace at *; omega,⟨r0.wf,r0.free,r0.low,by have := r0.high; omega⟩,p⟩

end Blanc.Lift.FlatSafeOwner.Reset
