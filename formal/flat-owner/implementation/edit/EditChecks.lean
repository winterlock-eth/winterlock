import FlatV.EditDigest
import FlatV.EditFront
import FlatV.RetireVerify

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G n role field : Nat} {tag dd : B256}
    {S : List B256} {f : SFunc} {r : Seg}

/-- The digest returned by the compiled helper for the actual signer, target,
key offset and possession flag. Its canonical preimage is a separate obligation. -/
def Hashed (s : Sevm) (b : Devm) (role : Nat) (after : Devm) (digest : B256) : Prop :=
  ∃ m gas t tail, SFunc.Run prog s (St b (Nat.toB256 role :: Nat.toB256 68 ::
    Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: tail) m gas) t_120c_c59 (.returned after) ∧
    after.stack = digest :: tail ∧ after.getStor = b.getStor

def Answer (s : Sevm) (b : Devm) (role field : Nat) : Prop :=
  ∃ base after digest key, base.getStor = b.getStor ∧ Hashed s base role after digest ∧
    Verified s after after.memory key digest (Nat.toB256 0) (slicePtr s field) (sliceLen s field)

theorem runDigest (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128)
    (space : Space M (editDigestSpace+n))
    (p : SFunc.RunCut prog s [] (St b (dd :: Nat.toB256 role :: Nat.toB256 68 ::
      Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G) (.callNext 59 f) r) :
    ∃ after digest gas, Hashed s b role after digest ∧ Space after.memory n ∧
      SFunc.RunCut prog s [] (St after (digest :: S) after.memory gas) f r := by
  obtain ⟨_,u,h,p⟩ := call (k := 59) (by decide) rfl p
  have free := edit_digest_space fork hs space h
  have same := unchanged (k := 59) fork (by decide) rfl h
  obtain ⟨Y,st,len⟩ := h.entry_stack_below id cert_check fork (k := 59) rfl rfl
    (List.take_append_drop 5 _).symm
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))
  change Y.length = 1 at len
  obtain ⟨digest,rfl⟩ := List.length_eq_one_iff.mp len
  rw [St.stack] at st
  rw [St.self st rfl] at p
  exact ⟨_,digest,_,⟨_,_,_,_,h,st,same⟩,free,p⟩

theorem verifyDigest {origin after : Devm} {digest key : B256}
    (fork : CoveredFork s.benvStat.fork) (init : b.getStor = origin.getStor)
    (hash : Hashed s b role after digest) (space : Space after.memory (192+(abiSpace+n)))
    (p : SFunc.RunCut prog s [] (St after (dd :: sliceLen s field :: slicePtr s field ::
      Nat.toB256 0 :: digest :: key :: tag :: S) after.memory G) (.callNext 91 f) r) :
    ∃ u gas, u.getStor = origin.getStor ∧ Space u.memory n ∧ Answer s origin role field ∧
      SFunc.RunCut prog s [] (St u S u.memory gas) f r := by
  obtain ⟨u,Y,_,same,len,⟨_,h⟩,p⟩ := skip (k := 91) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨verified,left⟩ := verifier_binding space fork h
  refine ⟨_,_,?_,left,⟨_,_,_,_,init,hash,verified⟩,p⟩
  obtain ⟨_,_,_,_,_,_,eq⟩ := hash
  exact same.trans (eq.trans init)

end Blanc.Lift.FlatSafeOwner.Edit
