import FlatV.SignQuery
import FlatV.SignVerify
import FlatV.VerifierPayload

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b u c d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The digest a vote signs, read on state `b`. -/
def signedDigest (s : Sevm) (b : Devm) :=
  approvalDigest s b (asked s) (voteNonce s)

/-- Every row ID `rowAt` returns fits a word. -/
theorem rowView_id_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).id < 2^256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;> simp only [blank, genesisData, loadData]
  all_goals first
    | decide
    | (split
       · exact sto_lt ..
       · unfold Flat.Storage.builtinId; repeat' split
         all_goals decide)

/-- Every key material `rowAt` returns fits a word. -/
theorem rowView_material_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).material < 2^256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;> simp only [blank, genesisData, loadData]
  all_goals first
    | decide
    | exact sto_lt ..
    | exact genesisMaterial_lt s b

/-- `_verify` accepted the vote, stated without memory (invoke's `Accepts`). `a` is the state the
vote read its row on and called `_verify` in: the entry's storage, and every account with code keeps
it (the nonce or `VERSION()` call came first). The row's profile is admitted and not retired
(`Gate`), it passed the presence test, and the verifier accepted the row's material, the approval
digest of that state, the index and the envelope's proof bytes: the pinned verifier of a built-in
profile, called in place, or the configured profile's adapter. -/
def Accepted (s : Sevm) (b : Devm) (idx : Nat) : Prop :=
  ∃ a, a.getStor = b.getStor ∧ CodeKept b a ∧
    Gate s a (voter s a).id ∧
    ObservedMatches a (voter s a).id (profileWord (sto a s.currentTarget) (voter s a).id) ∧
    Accepts s a (voter s a).id (profileWord (sto a s.currentTarget) (voter s a).id)
      (Nat.toB256 (voter s a).material) (Nat.toB256 (signedDigest s a)) (Nat.toB256 idx)
      (Nat.toB256 (voter s a).height) (signature s)

theorem proof_span (env : Envelope s b) : proofPtr s + proofLen s < 2^256 := by
  have hp := env.ptr
  have hl := env.length
  have hq := env.proof
  unfold proofPtr
  omega

theorem checked {f x y fe idx : Nat} (fork : CoveredFork s.benvStat.fork) (env : Envelope s b)
    (same : u.getStor = b.getStor) (kept : CodeKept b u) (sc : c.state = u.state)
    (frame : Held M f x y fe (rowView s u (row s))) (vote : VoteAt s M f (asked s) (voteNonce s))
    (p : SFunc.RunCut prog s [] (St c (Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2e20_c60 (.done (.returned d))) :
    Space d.memory 32 ∧ (idx < 2^64 → Accepted s b idx) := by
  rw [← rowView_state sc] at frame
  obtain ⟨a,m,sa,key,⟨ver⟩,_,_,space,_⟩ := verify fork frame vote env.row env.kind p
  refine ⟨space,fun index => ?_⟩
  have su : a.state = u.state := sa.trans sc
  have span := proof_span env
  have hr : voter s a = rowView s c (row s) := by rw [voter, rowView_state sa]
  have id : keyId m y = (voter s a).id := by
    unfold keyId
    rw [key.id, toNat_toB256', Nat.mod_eq_of_lt (rowView_id_lt s c (row s)), hr]
  have widths := rowView_widths s c (row s)
  have depth : (mword m (y+128)).toNat < 2^8 := by
    rw [key.height, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
    exact widths.2.2.1
  have pp : (Nat.toB256 (proofPtr s)).toNat = proofPtr s := by
    rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have pl : (Nat.toB256 (proofLen s)).toNat = proofLen s := by
    rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  have acc := (ver.accepts fork index depth (by rw [pp, pl]; exact span)).state ver.state
  rw [id, key.material, key.height, pp, pl, ← hr] at acc
  have gate := ver.gate
  have obs := ver.observed_at fork
  rw [id] at gate obs
  refine ⟨a,(getStor_of_state su).trans same,fun z hz => (getCode_of_state su z).trans (kept z hz),
    gate,obs,?_⟩
  unfold signedDigest signature
  rw [approvalDigest_state sa]
  exact acc

end Blanc.Lift.FlatSafeOwner.Sign
