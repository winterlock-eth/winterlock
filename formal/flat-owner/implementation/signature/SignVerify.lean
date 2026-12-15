import FlatV.SignApproval
import FlatV.EditAnswer

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The verifier is called with the voting row's material, the computed
approval digest, the checked index and the exact envelope proof bytes. -/
theorem verify {f i asked idx : Nat} {n : B256} {r : RowData}
    (fork : CoveredFork s.benvStat.fork) (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (height : r.height < 256) (id : r.id < 2^256) (index : idx < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_28f4_c51 (.done (.returned d))) :
    let profile := evmProfile s b r.id
    Space d.memory 32 ∧ Gate s b r.id ∧
      ∃ after, after.getStor = b.getStor ∧ ProfileMatches after profile ∧
      StaticAnswered s after (Nat.toB256 profile.adapter).toAdr
        (adapterInputAt profile r.material (approvalDigest s (sto b s.currentTarget) asked n) idx r.height
          (s.data.sliceD (Nat.toB256 (proofPtr s)).toNat (Nat.toB256 (proofLen s)).toNat 0)) (toU8 (be 32 1)) := by
  ow at p
  obtain ⟨_,u,digest,p⟩ := Edit.call (k := 83) (by decide) rfl p
  have free := frame.room
  rw [show (98000 : Nat) = 1536 + 96464 by decide] at free
  obtain ⟨stack,space,keep,init⟩ := approval fork free (by omega) vote hr hk digest
  rw [St.self stack rfl] at p
  ow at p
  obtain ⟨v,Y,_,_,len,⟨_,check⟩,p⟩ := Edit.skip (k := 92) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨verified,left⟩ := verifier_binding (n := 32) (space.weaken (by decide)) fork check
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨?_,?_⟩
  · obtain ⟨f,wf,fp,lo,hi⟩ := left
    rw [St.memory]
    exact ⟨f,by mem_disch,fp,lo,hi⟩
  have high := frame.room.high
  have low := frame.lo
  have eq : sto u s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun init) s.currentTarget)
  have profile : evmProfile s u r.id = evmProfile s b r.id := by
    unfold evmProfile words
    rw [eq]
  have key := (keep (i+128) (by omega) (by omega)).trans frame.id
  obtain ⟨_,after,same,matched,answer⟩ := Edit.answer_at (ptr := i+128) fork index
    (space.weaken (by decide)) (by omega) (by omega) id height
    key
    ((keep _ (by omega) (by omega)).trans frame.material)
    ((keep _ (by omega) (by omega)).trans frame.height) verified
  rw [profile] at matched answer
  obtain ⟨_,room⟩ := space
  have gate := Edit.enabled (ptr := i+128) room.wf (by omega) (by omega) id key verified
  have adm := gate.admitted
  have active := gate.unretired
  rw [eq] at adm active
  exact ⟨⟨adm,active⟩,after,same.trans init,matched,answer⟩

end Blanc.Lift.FlatSafeOwner.Sign
