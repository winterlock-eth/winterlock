import FlatV.ResetVerify
import FlatV.ResetCopy

/-! `reset` checks the acceptance: `_verify(_root(next), resetDigest(signer, next, true,
acceptance.deadline), 0, acceptance.proof)` (entry 124 up to the second plan copy). The
call runs after the release's `_verify`, on a state with the same storage and code. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b c d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The digest reads the state through its storage and the genesis key only. -/
theorem resetHash_eq {a : Devm} {role deadline : Nat} (st : sto a s.currentTarget = sto b s.currentTarget)
    (gm : genesisMaterial s a = genesisMaterial s b) :
    resetHash s a role deadline = resetHash s b role deadline := by
  unfold resetHash planWord rowView rawRow genesisData headOf
  simp only [st, gm]

/-- What the acceptance check establishes: on a state `row` with the entry's storage and
nonempty code, the verifier accepted the acceptance digest for the successor's root key at
`K` (index 0) over the acceptance proof slice. -/
def Consented (s : Sevm) (b : Devm) : Prop :=
  ∃ (row : Devm) (m : Mem) (K : Nat), row.getStor = b.getStor ∧
    (∀ z, (b.getCode z).toList ≠ [] → row.getCode z = b.getCode z) ∧ 128 ≤ K ∧ RootAt m K s ∧
    VerifiedAt s row m K (resetHash s row 1 (acceptDeadline s)) 0 (ptrAt s (acceptPos s)) (lenAt s (acceptPos s))

theorem accept {f n E x K : Nat} (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (ha : cdw s 196 < 2^64) (dl : acceptDeadline s < 2^64)
    (st : b.getStor = c.getStor) (code : ∀ z, (c.getCode z).toList ≠ [] → b.getCode z = c.getCode z)
    (root : RootAt M K s) (lo : 128 ≤ K) (hK : K + 192 ≤ f)
    (room : Room M f (digestSpace + (verifySpace + n)))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 K :: Nat.toB256 2177 :: Nat.toB256 E :: Nat.toB256 x ::
      Nat.toB256 (acceptPos s) :: Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) ::
      tag :: S) M G) t_086d_c124 (.done (.returned d))) :
    Consented s c ∧
    (s.data.length < 2^256 → (ptrAt s (acceptPos s)).toNat + (lenAt s (acceptPos s)).toNat < 2^256) ∧
    ∃ a m g fe, a.getStor = c.getStor ∧ (∀ z, (c.getCode z).toList ≠ [] → a.getCode z = c.getCode z) ∧
      a.logs = b.logs ∧ Room m fe n ∧ f ≤ fe ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 E :: Nat.toB256 x :: Nat.toB256 (acceptPos s) ::
        Nat.toB256 (releasePos s) :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_0881_c124 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,flo,hi⟩ := room
  unfold digestSpace verifySpace abiSpace at hi
  have ap : acceptPos s < 2^65 := by unfold acceptPos; omega
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 88) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := deadlineArg e
  clear e
  change SFunc.RunCut prog s [] (St b (Nat.toB256 (acceptDeadline s) :: _) _ _) _ _ at p
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 97) (by decide) rfl p
  have log1 := Edit.silentCall (k := 97) (by decide) rfl e
  obtain ⟨a1,m1,_,f1,sa1,rfl,r1,l1,u1,k1,_,_⟩ := digest (role := 1) (n := verifySpace+n) fork hs dl
    (by decide) ⟨wf,fp,flo,by unfold digestSpace verifySpace abiSpace; omega⟩ e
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
  have root1 := root.keep lo (fun i a h => k1 i a (by omega))
  obtain ⟨ver,a2,m2,g2,fe2,st2,code2,rfl,r2,l2,k2⟩ := verifyAtRun (n := n) fork lo (by omega) r1 e
  clear e
  have cc : ∀ z, (c.getCode z).toList ≠ [] → a1.getCode z = c.getCode z := fun z hz =>
    (getCode_of_state sa1 z).trans (code z hz)
  refine ⟨⟨a1,m1,K,(fromState sa1).trans st,cc,lo,root1,by rw [resetHash_state sa1]; exact ver⟩,span,
    a2,m2,g2,fe2,st2.trans ((fromState sa1).trans st),?_,log2.trans log1,r2,by omega,
    k1.thenKeep (fun i a h => k2 i a (by omega)) le_rfl,p⟩
  intro z hz
  rw [code2 z (by rwa [cc z hz]), cc z hz]

end Blanc.Lift.FlatSafeOwner.Reset
