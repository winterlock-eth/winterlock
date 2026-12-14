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

def Installed (s : Sevm) (d : Devm) := Stored s d (mapSlot (cdw s 36) 3) 68

theorem finishEdit {empty issuer survivor : B256} (fork : CoveredFork s.benvStat.fork)
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (init : b.getStor = initial.getStor)
    (space : Space M possessionSpace)
    (p : SFunc.RunCut prog s [] (St b (empty :: issuer :: survivor ::
      sliceLen s 292 :: slicePtr s 292 :: sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0eea_c61 (.done (.returned d))) :
    Possession s initial ∧ Installed s d := by
  ow at p
  onorm at p
  obtain ⟨_,p,height⟩ := enrollmentRead (k := 106) rfl enrollmentArg8 p
  change cdw s 196 < 256 at height
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · ow at p
    onorm at zero p
    obtain ⟨_,_,a,p⟩ := call (k := 96) (by decide) rfl p
    obtain ⟨ptr,room⟩ := space
    obtain ⟨_,_,rfl,_,key⟩ := copy (n := editDigestSpace + (192 + (abiSpace + (128 + writeSpace)))) room.free a
    obtain ⟨copied,free,_⟩ := key room
    have high := free.high
    have frame : KeyFrame _ ptr (proposedKey s) :=
      ⟨room.low,by omega,cdw_lt ..,height,copied.id,copied.material,copied.depth⟩
    ow at p
    onorm at p
    obtain ⟨_,_,same,preserved,left,p⟩ := runDigest (role := 1) (n := 192 + (abiSpace + (128 + writeSpace)))
      fork hs ht (by decide) init free frame le_rfl p
    ow at p
    onorm at p
    obtain ⟨_,_,_,left,answer,p⟩ := verifyDigest (field := 292) (n := 128+writeSpace) (role := 1) fork same preserved left p
    ow at p
    obtain ⟨u,Y,_,_,len,⟨_,reg⟩,p⟩ := skip (k := 99) fork (by decide) (by decide) rfl rfl
      (by exact .cons trivial (.cons trivial (.cons rfl .nil))) p
    change Y.length = 1 at len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨_,r⟩ := left
    obtain ⟨ready,_⟩ := grant r reg
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    refine ⟨.inl ⟨?_,answer⟩,transfer fork ht ⟨_,ready⟩ p⟩
    change cdw s 196 = 0
    rw [mask8] at zero
    omega
  ow at p
  obrto p with noProof
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at nonzero
  refine ⟨.inr ⟨?_,eqCheck_ne_zero noProof⟩,transfer fork ht (space.weaken (by decide)) p⟩
  change cdw s 196 ≠ 0
  rw [mask8] at nonzero
  omega

end Blanc.Lift.FlatSafeOwner.Edit
