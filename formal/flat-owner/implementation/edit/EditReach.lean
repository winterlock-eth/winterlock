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
    (ht : cdw s 36 < 2^128) (nz : keyWord s 68 0 ≠ 0)
    (init : b.getStor = initial.getStor) (space : Space M editSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0ce6_c61 (.returned d)) :
    ∃ checked, checked.getStor = initial.getStor ∧ ValidEnrollment s checked 68 ∧
      Answer s initial 0 260 ∧ Possession s initial ∧ Installed s d := by
  obtain ⟨_,base,_,_,_,same,⟨f,wf,fp,lo,hi⟩,p⟩ := rows (n := grantSpace) fork hs ht space run
  ow at p
  onorm at p
  have go := runDigest (n := 192+(abiSpace+(192+possessionSpace))) fork hs (p := p)
  obtain ⟨_,_,_,hash,free,p⟩ := go ⟨f,by mem_disch,fp,lo,hi⟩
  ow at p
  onorm at p
  obtain ⟨checked,_,eq,left,answer,p⟩ := verifyDigest (field := 260) (n := 192+possessionSpace)
    fork (same.trans init) hash free p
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
  refine ⟨checked,eq,valid,answer,?_⟩
  exact finishEdit fork hs ht (stor.trans eq) ready p

end Blanc.Lift.FlatSafeOwner.Edit
