import FlatV.EditChecks
import FlatV.EditTransfer

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def possessionSpace := 192 + (editDigestSpace + (192 + (abiSpace + (128 + writeSpace))))

def Possession (s : Sevm) (b : Devm) : Prop :=
  (keyWord s 68 128 = 0 ∧ Answer s b (proposedKey s) 1 292) ∨ (keyWord s 68 128 ≠ 0 ∧ sliceLen s 292 = 0)

theorem finishEdit {empty : B256} {i ptr : Nat} (fork : CoveredFork s.benvStat.fork)
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (hsur : cdw s 324 < 2^128) (init : b.getStor = initial.getStor)
    (space : Room M ptr possessionSpace) (issuer : IssuerAt s initial M i ptr)
    (p : SFunc.RunCut prog s [] (St b (empty :: Nat.toB256 i :: Nat.toB256 (cdw s 324) ::
      sliceLen s 292 :: slicePtr s 292 :: sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fa4_c65 (.done (.returned d))) :
    Possession s initial ∧ Applied s initial d ∧ Manager s d (Nat.toB256 (cdw s 324)) ∧
      Logged s initial d b.logs := by
  ow at p
  onorm at p
  obtain ⟨_,p,height⟩ := enrollmentRead (k := 107) rfl enrollmentArg8 p
  change cdw s 196 < 256 at height
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · ow at p
    onorm at zero p
    obtain ⟨_,_,a,p⟩ := call (k := 97) (by decide) rfl p
    have room := space
    obtain ⟨_,_,rfl,_,key⟩ := copy (n := editDigestSpace + (192 + (abiSpace + (128 + writeSpace)))) room.free a
    obtain ⟨copied,free,keep⟩ := key room
    have high := free.high
    have frame : KeyFrame _ ptr (proposedKey s) :=
      ⟨room.low,by omega,cdw_lt ..,height,copied.id,copied.material,copied.depth⟩
    ow at p
    onorm at p
    obtain ⟨_,_,_,same,digestLogs,preserved,left,old,p⟩ := runDigest (role := 1) (n := 192 + (abiSpace + (128 + writeSpace)))
      fork hs ht (by decide) init free (issuer.move keep (by omega)) frame le_rfl p
    ow at p
    onorm at p
    obtain ⟨_,_,_,checked,answerLogs,left,saved,answer,p⟩ := verifyDigest (field := 292) (n := 128+writeSpace) (role := 1) fork same preserved left old p
    ow at p
    obtain ⟨_,u,reg,p⟩ := call (k := 100) (by decide) rfl p
    have regLogs := silentCall (k := 100) (by decide) rfl reg
    have unchangedReg := unchanged (k := 100) fork (by decide) rfl reg
    onorm at reg
    obtain ⟨ready,intact,stack,nz⟩ := grant left reg
    rw [St.self stack rfl] at p
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    have depth : keyWord s 68 128 = 0 := by
      change cdw s 196 = 0
      rw [mask8] at zero
      omega
    refine ⟨.inl ⟨depth,answer⟩,?_⟩
    rw [← show acceptance s = factHash 2 (cdw s 68) from ite_eq_left depth] at p
    obtain ⟨post,manager,logs⟩ :=
      transfer fork hs ht hsur ready (unchangedReg.trans checked) (saved.move intact (by omega)) (fun _ => nz) p
    rw [regLogs,answerLogs,digestLogs] at logs
    exact ⟨post,manager,logs⟩
  ow at p
  obrto p with noProof
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at nonzero
  have depth : keyWord s 68 128 ≠ 0 := by
    change cdw s 196 ≠ 0
    rw [mask8] at nonzero
    omega
  refine ⟨.inr ⟨depth,eqCheck_ne_zero noProof⟩,?_⟩
  have ready : Room M ptr writeSpace :=
    ⟨space.wf,space.free,space.low,lt_of_le_of_lt (Nat.add_le_add_left (by decide : writeSpace ≤ possessionSpace) _) space.high⟩
  rw [← show Nat.toB256 (acceptance s) = Nat.toB256 0 by rw [acceptance,ite_eq_right depth]] at p
  exact transfer fork hs ht hsur ready init issuer (fun h => (depth h).elim) p

end Blanc.Lift.FlatSafeOwner.Edit
