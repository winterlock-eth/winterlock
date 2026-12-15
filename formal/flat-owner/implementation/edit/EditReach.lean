import FlatV.EditDelete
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
    (ht : cdw s 36 < 2^128) (hsur : cdw s 324 < 2^128)
    (init : b.getStor = initial.getStor) (space : Space M editSpace)
    (run : SFunc.Run prog s (St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0ce6_c61 (.returned d)) :
    Answer s initial (issuerKey s initial) 0 260 ∧
    Manager s d (Nat.toB256 (cdw s 324)) ∧
    (keyWord s 68 0 = 0 → Removed s initial d ∧ d.logs = b.logs ++ [deletedLog s]) ∧
    (keyWord s 68 0 ≠ 0 → ∃ checked, checked.getStor = initial.getStor ∧ ValidEnrollment s checked 68 ∧
      Possession s initial ∧ Applied s initial d ∧ Logged s initial d b.logs) := by
  obtain ⟨_,base,_,i,f,same,rowLogs,⟨wf,fp,lo,hi⟩,issuer,key,p⟩ := rows (n := grantSpace) fork hs ht space run
  have le := issuer.high
  ow at p
  onorm at p
  have st : sto b s.currentTarget = sto initial s.currentTarget :=
    funext (sto_of_stor (congrFun init) s.currentTarget)
  have old : issuerKey s b = issuerKey s initial := by unfold issuerKey lookup; rw [st]
  rw [old] at key
  have target : lookup s b 36 = lookup s initial 36 := by unfold lookup; rw [st]
  rw [target] at p
  have src : IssuerAt s initial base.memory i f := by
    refine ⟨issuer.low,issuer.high,issuer.ptr,?_,?_⟩
    · unfold lookup
      rw [← st]
      exact issuer.stamp
    · rw [← old]
      exact issuer.id
  have ptr := issuer.ptr
  unfold mword at ptr
  rw [ptr] at p
  have go := runDigest (i := i) (ptr := i+128) (k := issuerKey s initial) (role := 0) (n := 192+(abiSpace+(192+possessionSpace)))
    fork hs ht (by decide) (same.trans init) (next := f) (p := p)
  obtain ⟨_,_,_,eq,digestLogs,preserved,free,source,p⟩ := go ⟨by mem_disch,fp,lo,hi⟩
    (src.move (fun _ _ _ => rfl) le_rfl) (key.transport (fun _ _ _ => rfl) le) le
  ow at p
  onorm at p
  obtain ⟨checked,_,_,eq,answerLogs,left,oldKey,answer,p⟩ := verifyDigest (field := 260) (n := 192+possessionSpace)
    (role := 0) fork eq preserved free source p
  refine ⟨answer,?_⟩
  ow at p
  have bound := cdw_lt s 68
  simp only [Nat.reducePow] at bound
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · onorm at zero
    have z : keyWord s 68 0 = 0 := by change cdw s 68 = 0; omega
    have space : Space checked.memory (192+possessionSpace) := ⟨_,left⟩
    have norm : (Nat.toB256 (lookup s initial 36).stamp =? 0) =
        Nat.toB256 (if (lookup s initial 36).stamp % 2^256 = 0 then 1 else 0) := by onorm
    simp only [Nat.reducePow] at norm
    rw [← norm] at p
    obtain ⟨removed,manager,logs⟩ := remove fork ht hsur eq (space.weaken (by decide)) p
    rw [answerLogs,digestLogs,rowLogs] at logs
    exact ⟨manager,fun _ => ⟨removed,logs⟩,fun nz => (nz z).elim⟩
  onorm at nonzero
  have nz : keyWord s 68 0 ≠ 0 := by change cdw s 68 ≠ 0; omega
  ow at p
  onorm at p
  obtain ⟨_,_,val,p⟩ := call (k := 122) (by decide) rfl p
  have validationLogs := silentCall (k := 122) (by decide) rfl val
  obtain ⟨valid,⟨ready,keep⟩,stor,stack⟩ := enrollment_valid_frame left fork val
  rw [St.self stack rfl] at p
  obtain ⟨pos,post,manager,logs⟩ := finishEdit fork hs ht hsur (stor.trans eq) ready (oldKey.move keep (by omega)) p
  rw [validationLogs,answerLogs,digestLogs,rowLogs] at logs
  exact ⟨manager,fun z => (nz z).elim,fun _ => ⟨checked,eq,valid,pos,post,logs⟩⟩

end Blanc.Lift.FlatSafeOwner.Edit
