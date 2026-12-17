import FlatV.ResetGuard
import FlatV.ResetDigest
import FlatV.RetireVerify
import FlatV.RetireSlice
import FlatV.EditLogFrame

/-! `reset` checks the release: `_verify(issuer.key, resetDigest(signer, next, false,
release.deadline), 0, release.proof)` (entry 8 up to the plan copy). -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem slicePos {a : Nat} (_h : a < 2^65) : Nat.toB256 a + Nat.toB256 32 = Nat.toB256 (a + 32) := by
  rw [add_eq]

/-- What the release check establishes: the verifier accepted the release digest for the
issuer's key at `y` (index 0) over the release proof slice. -/
def Released (s : Sevm) (b : Devm) : Prop :=
  ∃ (row : Devm) (m : Mem) (f f1 x y : Nat), row.state = b.state ∧ 128 ≤ f ∧
    RowAt m f f1 x y (rowView s b (cdw s 4)) ∧
    VerifiedAt s row m y (resetHash s b 0 (releaseDeadline s)) 0 (ptrAt s (releasePos s)) (lenAt s (releasePos s))

theorem Released.state {a : Devm} (h : a.state = b.state) : Released s a ↔ Released s b := by
  unfold Released
  rw [rowView_state h, resetHash_state h]
  constructor
  · rintro ⟨row,m,f,f1,x,y,sr,lo,at_,v⟩
    exact ⟨row,m,f,f1,x,y,sr.trans h,lo,at_,v⟩
  · rintro ⟨row,m,f,f1,x,y,sr,lo,at_,v⟩
    exact ⟨row,m,f,f1,x,y,sr.trans h.symm,lo,at_,v⟩

theorem release {f f1 fe n x y E : Nat} (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (hr : cdw s 164 < 2^64) (dl : releaseDeadline s < 2^64)
    (at1 : RowAt M f f1 x y (rowView s b (cdw s 4))) (lo : 128 ≤ f) (le : f1 ≤ fe)
    (room : Room M fe (digestSpace + (verifySpace + n)))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
      Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_07c8_c8 (.done (.returned d))) :
    Released s b ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 ∧
    (s.data.length < 2^256 → (ptrAt s (releasePos s)).toNat + (lenAt s (releasePos s)).toNat < 2^256) ∧
    ∃ a m g fe', a.getStor = b.getStor ∧ (∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z) ∧
      a.logs = b.logs ∧ RowAt m f f1 x y (rowView s b (cdw s 4)) ∧ Room m fe' n ∧ fe ≤ fe' ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
        Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_07ef_c8 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,flo,hi⟩ := room
  unfold digestSpace verifySpace abiSpace at hi
  have pt := at1.ptr
  unfold mword at pt
  have xh := at1.hi
  have yh := at1.qhi
  have ylo := at1.qlo
  have rp : releasePos s < 2^65 := by unfold releasePos; omega
  ow at p
  onorm at p
  simp only [pt, List.set] at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := deadlineArg e
  clear e
  change SFunc.RunCut prog s [] (St b (Nat.toB256 (releaseDeadline s) :: _) _ _) _ _ at p
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 97) (by decide) rfl p
  have log1 := Edit.silentCall (k := 97) (by decide) rfl e
  obtain ⟨a1,m1,_,f1',sa1,rfl,r1,l1,u1,k1,era,who⟩ := digest (role := 0) (n := verifySpace+n) fork hs dl
    (by decide) ⟨by mem_disch,by mem_simp; exact fp,flo,by unfold digestSpace verifySpace abiSpace; omega⟩ e
  clear e
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 121) (by decide) rfl p
  have span := fun data => readSlice_span data e
  obtain ⟨_,rfl⟩ := readSlice e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 122) (by decide) rfl p
  have log2 := Edit.silentCall (k := 122) (by decide) rfl e
  have k0 : Keeps M ((M.read x 32).2) f1 := fun i a h => by unfold mword; mem_simp
  have at2 := at1.keep lo (k0.thenKeep k1 le)
  obtain ⟨ver,a2,m2,g2,fe2,st2,code2,rfl,r2,l2,k2⟩ := verifyAtRun (n := n) fork (by omega) (by omega) r1 e
  clear e
  refine ⟨⟨a1,m1,f,f1,x,y,sa1,lo,at2,ver⟩,era,who,span,a2,m2,g2,fe2,st2.trans (fromState sa1),?_,?_,
    at2.keep lo (fun i a h => k2 i a (by omega)),r2,by omega,p⟩
  · intro z hz
    have ea := getCode_of_state sa1 z
    rw [code2 z (by rwa [ea]), ea]
  · exact log2.trans log1

end Blanc.Lift.FlatSafeOwner.Reset
