import FlatV.EditDigest
import FlatV.EditRows
import FlatV.RetireVerify

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {G n role field ptr : Nat} {tag dd : B256}
    {S : List B256} {f : SFunc} {r : Seg} {k : SigningKey}

def Answer (s : Sevm) (b : Devm) (k : SigningKey) (role field : Nat) : Prop :=
  ∃ after ptr, after.getStor = b.getStor ∧ KeyFrame after.memory ptr k ∧
    Space after.memory (192+abiSpace) ∧ Verified s after after.memory (Nat.toB256 ptr)
      (Nat.toB256 (editHash s (sto b s.currentTarget) role)) (Nat.toB256 0)
      (slicePtr s field) (sliceLen s field)

/-- The digest uses the original storage and preserves the key that the
caller left below the allocator's free pointer. -/
theorem runDigest {origin : Devm} {next : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (flag : role ≤ 1) (init : b.getStor = origin.getStor)
    (room : Room M next (editDigestSpace+n)) (key : KeyFrame M ptr k) (le : ptr+192 ≤ next)
    (p : SFunc.RunCut prog s [] (St b (dd :: Nat.toB256 role :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 59 f) r) :
    ∃ after gas, after.getStor = origin.getStor ∧ KeyFrame after.memory ptr k ∧ Space after.memory n ∧
      SFunc.RunCut prog s [] (St after (Nat.toB256 (editHash s (sto origin s.currentTarget) role) :: S)
        after.memory gas) f r := by
  obtain ⟨_,u,h,p⟩ := call (k := 59) (by decide) rfl p
  obtain ⟨st,free,keep⟩ := edit_digest_bytes fork hs ht flag room h
  have same := unchanged (k := 59) fork (by decide) rfl h
  rw [show sto b s.currentTarget = sto origin s.currentTarget from
    funext (sto_of_stor (congrFun init) s.currentTarget)] at st
  rw [St.self st rfl] at p
  exact ⟨_,_,same.trans init,key.transport keep le,free,p⟩

theorem verifyDigest {origin after : Devm}
    (fork : CoveredFork s.benvStat.fork) (init : after.getStor = origin.getStor)
    (key : KeyFrame after.memory ptr k) (space : Space after.memory (192+(abiSpace+n)))
    (p : SFunc.RunCut prog s [] (St after (dd :: sliceLen s field :: slicePtr s field ::
      Nat.toB256 0 :: Nat.toB256 (editHash s (sto origin s.currentTarget) role) :: Nat.toB256 ptr ::
      tag :: S) after.memory G) (.callNext 91 f) r) :
    ∃ u gas, u.getStor = origin.getStor ∧ Space u.memory n ∧ Answer s origin k role field ∧
      SFunc.RunCut prog s [] (St u S u.memory gas) f r := by
  obtain ⟨u,Y,_,same,len,⟨_,h⟩,p⟩ := skip (k := 91) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨verified,left⟩ := verifier_binding space fork h
  exact ⟨_,_,same.trans init,left,⟨_,_,init,key,space.weaken (by omega),verified⟩,p⟩

end Blanc.Lift.FlatSafeOwner.Edit
