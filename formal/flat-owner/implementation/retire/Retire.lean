import FlatV.RetireFront
import FlatV.RetireWrite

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
    (h68 : cdw s 68 < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 survivor :: Nat.toB256 (signedPos s) :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0d47_c93 (.returned d)) :
    Manager s b (Nat.toB256 signer) ∧ s.benvStat.time.toNat ≤ deadlineOf s % 2^64 ∧ signer / 2^64 ≠ group ∧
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
  obtain ⟨now,differ,a,m,g,x,y,f1,f2,sa,la,at1,l12,r2,p⟩ := beforeVerify fork r0 hs hg h68 p
  rw [rowView_state sa0, retireDigestWord_state sa0] at *
  refine ⟨mgr,now,differ,a,m,g,x,y,f1,f2,sa.trans sa0,la.trans log0,at1.lower l0,l12,r2,p⟩

end Blanc.Lift.FlatSafeOwner
