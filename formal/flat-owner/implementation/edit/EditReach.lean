import FlatV.EditRows
import FlatV.EditPossession

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Both lookups may take the stale path. Reserve the larger possession
path even for a tree, where the second verifier is skipped. -/
def grantSpace := editDigestSpace + (192 + (abiSpace + (192 + possessionSpace)))
def editSpace := 960 + (960 + grantSpace)

theorem reach (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (ht : cdw s 36 < 2^128)
    (init : b.getStor = initial.getStor) (space : Space M editSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0ce6_c61 (.returned d)) :
    Answer s initial (issuerKey s initial) 0 260 ∧
    (keyWord s 68 0 ≠ 0 → ∃ checked, checked.getStor = initial.getStor ∧ ValidEnrollment s checked 68 ∧
      Possession s initial ∧ Installed s d) := by
  obtain ⟨_,base,_,_,i,f,same,⟨wf,fp,lo,hi⟩,le,ptr,key,p⟩ := rows (n := grantSpace) fork hs ht space run
  ow at p
  onorm at p
  have st : sto b s.currentTarget = sto initial s.currentTarget :=
    funext (sto_of_stor (congrFun init) s.currentTarget)
  have old : issuerKey s b = issuerKey s initial := by unfold issuerKey lookup; rw [st]
  rw [old] at key
  unfold mword at ptr
  rw [ptr] at p
  have go := runDigest (ptr := i+128) (k := issuerKey s initial) (role := 0) (n := 192+(abiSpace+(192+possessionSpace)))
    fork hs ht (by decide) (same.trans init) (next := f) (p := p)
  obtain ⟨_,_,eq,preserved,free,p⟩ := go ⟨by mem_disch,fp,lo,hi⟩ (key.transport (fun _ _ _ => rfl) le) le
  ow at p
  onorm at p
  obtain ⟨checked,_,eq,left,answer,p⟩ := verifyDigest (field := 260) (n := 192+possessionSpace)
    (role := 0) fork eq preserved free p
  refine ⟨answer,?_⟩
  intro nz
  ow at p
  rcases ric_branch p with ⟨bad,_,p⟩ | ⟨_,_,p⟩
  · onorm at bad
    change cdw s 68 ≠ 0 at nz
    have := cdw_lt s 68
    simp only [Nat.reducePow] at this
    omega
  ow at p
  onorm at p
  obtain ⟨_,_,val,p⟩ := call (k := 122) (by decide) rfl p
  obtain ⟨valid,ready,stor,stack⟩ := enrollment_valid_frame left fork val
  rw [St.self stack rfl] at p
  refine ⟨checked,eq,valid,?_⟩
  exact finishEdit fork hs ht (stor.trans eq) ready p

end Blanc.Lift.FlatSafeOwner.Edit
