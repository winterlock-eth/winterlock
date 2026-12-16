import FlatV.SignProof
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b a d : Devm}

/-- The runtimes that answer for profile `id` (read as `p`) are leanSPHINCS-f's, at ordinary
addresses: the pinned verifier of the built-in profile (code 1), which the owner calls in place,
or, for a configured profile, its adapter and dependency (`LsfPins`). -/
def LsfPinned (s : Sevm) (b : Devm) (id : Nat) (p : Profile) : Prop :=
  (builtinCode id = 1 ∧
    b.getCode (Nat.toB256 (builtinProfile 1).dependency).toAdr = LeanSphincsFVerifier.code ∧
    s.benvStat.rules.isPrecomp (Nat.toB256 (builtinProfile 1).dependency).toAdr = false) ∨
  (builtinCode id = 0 ∧ LsfPins s b p)

/-- Pinned code stays where a call keeps every nonempty code. -/
theorem LsfPinned.keep {id : Nat} {p : Profile} (h : LsfPinned s b id p) (kept : CodeKept b a) :
    LsfPinned s a id p := by
  have ver : LeanSphincsFVerifier.code.toList ≠ [] := by
    intro e
    have : LeanSphincsFVerifier.code.size = 0 := by
      rw [ByteArray.size_eq_length_toList, e]; rfl
    exact absurd this (by decide +kernel)
  have ada : LeanSphincsProfile.code.toList ≠ [] := by
    intro e
    have : LeanSphincsProfile.code.size = 0 := by
      rw [ByteArray.size_eq_length_toList, e]; rfl
    exact absurd this (by decide +kernel)
  rcases h with ⟨hb,code,ord⟩ | ⟨hb,pins⟩
  · exact Or.inl ⟨hb,(kept _ (by rw [code]; exact ver)).trans code,ord⟩
  · refine Or.inr ⟨hb,(kept _ (by rw [pins.adapter]; exact ada)).trans pins.adapter,pins.ordinary,
      (kept _ (by rw [pins.verifier]; exact ver)).trans pins.verifier,pins.dependency⟩

/-- leanSPHINCS-f's answer, read through the pinned runtimes: a 4,660-byte proof that verifies
under the key and digest. Index and height are zero (a reusable key). -/
theorem lsf_accepts {id key digest : Nat} {p : Profile} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (pinned : LsfPinned s a id p)
    (hk : key < 2^256) (hd : digest < 2^256)
    (yes : Accepts s a id p (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig) :
    sig.length = 4660 ∧
      LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  rcases pinned with ⟨hb,code,ord⟩ | ⟨hb,pins⟩
  · rcases yes with ⟨_,acc⟩ | ⟨h0,_⟩
    · unfold BuiltinAccepts at acc
      rw [hb, ite_eq_left rfl] at acc
      obtain ⟨_,_,len,out,answer,_⟩ := acc
      unfold lsfBytes at answer
      rw [toBytes_toB256, toBytes_toB256, ← List.append_assoc] at answer
      exact (lsf_of_answer code ord (by omega) answer).2
    · rw [hb] at h0
      exact absurd h0 (by decide)
  · rcases yes with ⟨h0,_⟩ | ⟨_,bound,answer⟩
    · exact absurd hb h0
    · rw [toNat_toB256', toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd] at answer
      exact adapter_lsf_verify fork pins bound answer

/-- Every key material `rowAt` returns fits a word. -/
theorem rowView_material_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).material < 2^256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;> simp only [blank, genesisData, loadData]
  all_goals first
    | decide
    | exact sto_lt ..
    | exact genesisMaterial_lt s b

/-- The reference signature covers the approval digest of the selected row, on the state the vote
read it in. -/
def LsfCheck (s : Sevm) (b : Devm) : Prop :=
  ∃ a, a.getStor = b.getStor ∧ CodeKept b a ∧
    let r := voter s a
    let p := profileWord (sto a s.currentTarget) r.id
    let digest := signedDigest s a
    let sig := signature s
    Accepts s a r.id p (Nat.toB256 r.material) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig ∧
    (LsfPinned s a r.id p → sig.length = 4660 ∧
      LeanSphincsF.verify LsfEvm.Hk (be 32 r.material) (be 32 digest) (sig.map UInt8.toNat) = true)

/-- Both signature selectors use index zero for a reusable voter. -/
theorem signed_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height = 0) (run : Exec 0 s b (.ok d)) : LsfCheck s b := by
  obtain ⟨_,_,_,idx,rule,post⟩ := signed_path image fresh fork sel run
  have zero := (rule.resolve_right (fun tree => tree.1 height)).2.2
  subst idx
  obtain ⟨a,same,kept,_,_,yes⟩ := (post (by decide)).1
  obtain ⟨_,_,_,fheight,_⟩ := rowView_stored (s := s) (z := row s) same
  have h0 : (voter s a).height = 0 := by
    rw [voter, fheight]
    exact height
  rw [h0] at yes
  refine ⟨a,same,kept,yes,fun pinned => ?_⟩
  exact lsf_accepts fork pinned (rowView_material_lt s a (row s)) (Hk_lt _) yes

end Blanc.Lift.FlatSafeOwner.Sign
