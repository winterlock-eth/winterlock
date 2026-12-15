import FlatV.EditPermission
import FlatV.EditReach
import FlatV.EditAnswer

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- A successful response for exactly the requested profile, material,
digest, index, height and proof. This makes no assumption about the
cryptographic implementation behind the adapter. -/
def Accepted (s : Sevm) (b : Devm) (k : SigningKey) (role field : Nat) : Prop :=
  let profile := evmProfile s b k.id
  let digest := editHash s (sto b s.currentTarget) role
  let proof := s.data.sliceD (slicePtr s field).toNat (sliceLen s field).toNat 0
  Gate s b k.id ∧ (sliceLen s field).toNat ≤ 32768 ∧
    ∃ after, after.getStor = b.getStor ∧ ProfileMatches after profile ∧
      StaticAnswered s after (Nat.toB256 profile.adapter).toAdr
        (adapterInputAt profile k.material digest 0 k.height proof) (toU8 (be 32 1))

theorem Answer.accepted {k : SigningKey} {role field : Nat}
    (fork : CoveredFork s.benvStat.fork) (a : Answer s b k role field) : Accepted s b k role field := by
  obtain ⟨after,ptr,same,key,space,verified⟩ := a
  obtain ⟨cap,post,storage,matchesCode,reply⟩ := answer_at (idx := 0) fork (by decide)
    space key.lo key.hi key.bound key.fits key.id key.material key.height verified
  obtain ⟨_,room⟩ := space
  have gate := enabled room.wf key.lo key.hi key.bound key.id verified
  have eq : sto after s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  have prof : evmProfile s after k.id = evmProfile s b k.id := by
    unfold evmProfile words
    rw [eq]
  rw [prof] at matchesCode reply
  refine ⟨?_,cap,post,storage.trans same,matchesCode,reply⟩
  have adm := gate.admitted
  have active := gate.unretired
  rw [eq] at adm active
  exact ⟨adm,active⟩

/-- All permission paths test a nonzero bit. A stale issuer would have
been replaced by the blank row and could not have passed. -/
def CurrentIssuer (s : Sevm) (b : Devm) : Prop :=
  let w := sto b s.currentTarget
  let r := rowData w (mapSlot (cdw s 4) 3)
  w 0 % 2^64 = r.era ∧ rowHead w (cdw s 4) = r.epoch ∧ lookup s b 4 = r

theorem Allowed.current (allowed : Allowed s b) : CurrentIssuer s b := by
  have live : lookup s b 4 ≠ blank := by
    intro blanked
    simp only [Allowed,blanked] at allowed
    split_ifs at allowed
    · exact allowed.1 rfl
    rcases allowed with manage | issue
    · exact manage rfl
    exact (by decide : blank.rights &&& 12 ≠ 12) issue.2.2.2.1
  unfold CurrentIssuer
  simp only [lookup,lookupData] at live ⊢
  split_ifs at * with era epoch
  · exact ⟨era,epoch,rfl⟩
  all_goals exact (live rfl).elim

/-- Every successful edit, including removal, requires the current
issuer's grant for this exact target, previous head and proposed tuple. -/
theorem edit_grant (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) :
    CurrentIssuer s b ∧ Accepted s b (issuerKey s b) 0 260 := by
  have allowed := edit_permission image fresh fork sel run
  obtain ⟨_,_,_,_,_,_,init,_,hs,ht,hsur,start,body⟩ := dispatch image fresh sel run
  have grant := (reach fork hs ht hsur init ⟨_,start _ (by decide)⟩ body).1
  exact ⟨allowed.current,grant.accepted fork⟩

end Blanc.Lift.FlatSafeOwner.Edit
