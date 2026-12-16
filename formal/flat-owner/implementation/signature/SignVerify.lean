import FlatV.SignApproval
import FlatV.RetireVerify

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_verify` is called with the voting row's key (at `y`), the computed approval digest, the
checked index and the exact envelope proof slice, on a state equal to the vote's. The key words
are still the row's at the call. `_vote` then returns two words and the caller has room for the
magic word. -/
theorem verify {f x y fe asked idx : Nat} {n : B256}
    (fork : CoveredFork s.benvStat.fork) (frame : Held M f x y fe (rowView s b (row s)))
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2e20_c60 (.done (.returned d))) :
    ∃ a m, a.state = b.state ∧ RowAt m (f+192) fe x y (rowView s b (row s)) ∧
      VerifiedAt s a m y (approvalDigest s b asked n) idx (Nat.toB256 (proofPtr s)) (Nat.toB256 (proofLen s)) ∧
      d.getStor = b.getStor ∧ CodeKept b d ∧ Space d.memory 32 ∧ ∃ v w, d.stack = v :: w :: S := by
  have xhi := frame.key.hi
  have yhi := frame.key.qhi
  have ylo := frame.key.qlo
  have key := frame.key
  obtain ⟨a,m,g,fe',sa,room,le,keep,p⟩ := approval fork frame vote hr hk p
  have rh := room.high
  ow at p
  obtain ⟨_,D,e,p⟩ := call (k := 122) (by decide) rfl p
  have room' : Room m fe' (verifySpace + 32) :=
    ⟨room.wf, room.free, room.low, by unfold verifySpace abiSpace; omega⟩
  obtain ⟨verified,a2,m2,g2,fe2,st2,code2,rfl,r2,_,_⟩ :=
    verifyAtRun fork (by omega) (by omega) room' e
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have codeA : CodeKept b a := fun z _ => getCode_of_state sa z
  refine ⟨a,m,sa,key.keep (by omega) keep,verified,?_,?_,?_,_,_,rfl⟩
  · funext z
    rw [St_getStor, congrFun st2 z]
    exact congrFun (getStor_of_state sa) z
  · intro z hz
    rw [St_getCode]
    exact (code2 z (by rw [codeA z hz]; exact hz)).trans (codeA z hz)
  · rw [St.memory]
    have w2 := r2.wf
    refine ⟨fe2, by mem_disch, ?_, r2.low, r2.high⟩
    have f2 := r2.free
    mem_simp
    exact f2

end Blanc.Lift.FlatSafeOwner.Sign
