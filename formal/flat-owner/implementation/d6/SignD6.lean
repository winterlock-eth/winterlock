import FlatV.SignLeaf
import FlatV.D6Adapter
import FlatV.D6Builtin

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
variable {s : Sevm} {b a d : Devm}

/-- The runtimes that answer for profile `id` (read as `p`) are D6's, at ordinary addresses:
the pinned WOTS verifier of the built-in D6 profile (code 3), which the owner calls in place
after making the adapter's checks itself, or a configured profile's adapter and dependency
(`D6Pins`). -/
def D6Pinned (s : Sevm) (b : Devm) (id : Nat) (p : Profile) : Prop :=
  (builtinCode id = 3 ∧
    b.getCode (Nat.toB256 (builtinProfile 3).dependency).toAdr = WotsVerifierD6.code ∧
    s.benvStat.rules.isPrecomp (Nat.toB256 (builtinProfile 3).dependency).toAdr = false) ∨
  (builtinCode id = 0 ∧ D6Pins s b p)

/-- Pinned code stays where a call keeps every nonempty code. -/
theorem D6Pinned.keep {id : Nat} {p : Profile} (h : D6Pinned s b id p) (kept : CodeKept b a) :
    D6Pinned s a id p := by
  have ver : WotsVerifierD6.code.toList ≠ [] := by
    intro e
    have : WotsVerifierD6.code.size = 0 := by
      rw [ByteArray.size_eq_length_toList, e]; rfl
    exact absurd this (by decide +kernel)
  have ada : D6Profile.code.toList ≠ [] := by
    intro e
    have : D6Profile.code.size = 0 := by
      rw [ByteArray.size_eq_length_toList, e]; rfl
    exact absurd this (by decide +kernel)
  rcases h with ⟨hb,code,ord⟩ | ⟨hb,pins⟩
  · exact Or.inl ⟨hb,(kept _ (by rw [code]; exact ver)).trans code,ord⟩
  · refine Or.inr ⟨hb,(kept _ (by rw [pins.adapter]; exact ada)).trans pins.adapter,pins.ordinary,
      (kept _ (by rw [pins.verifier]; exact ver)).trans pins.verifier,pins.dependency⟩

/-- D6's answer, read through the pinned runtimes, is the reference acceptance of the
committed tree's root at the leaf (`D6Valid`): from the owner's in-place check (`d6_leaf`) for
the built-in profile, from the adapter (`adapter_d6_verify`) for a configured one. -/
theorem d6_accepts {w : Nat → Nat} {id key digest idx height : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (pinned : D6Pinned s a id (profileWord w id))
    (hw : ∀ k, w k < 2^256) (hk : key < 2^256) (hd : digest < 2^256) (hi : idx < 2^64)
    (hh : height < 2^8)
    (yes : Accepts s a id (profileWord w id) (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 idx)
      (Nat.toB256 height) sig) :
    D6Valid (profileWord w id) key digest idx height sig := by
  rcases pinned with ⟨hb,code,ord⟩ | ⟨hb,pins⟩
  · rcases yes with ⟨_,acc⟩ | ⟨h0,_⟩
    · unfold BuiltinAccepts at acc
      rw [hb, ite_eq_right (by decide), ite_eq_right (by decide)] at acc
      have leaf := d6_leaf acc code ord
      rw [toNat_toB256', toNat_toB256', toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt hk,
        Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : idx < 2^256), Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt (by omega : height < 2^256), Nat.mod_eq_of_lt (by omega : height < 256)]
        at leaf
      have p3 : profileWord w id = builtinProfile 3 := by
        unfold profileWord
        rw [hb, ite_eq_left (by decide)]
      rw [p3]
      exact ⟨rfl,leaf⟩
    · rw [hb] at h0
      exact absurd h0 (by decide)
  · rcases yes with ⟨h0,_⟩ | ⟨_,bound,answer⟩
    · exact absurd hb h0
    · have table : profileWord w id = tableAt w (mapSlot id 4) := by
        unfold profileWord
        rw [hb, ite_eq_right (by decide)]
      have dep : (profileWord w id).dependency < 2^160 := by
        rw [table]
        exact Nat.mod_lt _ (by decide)
      have params : (profileWord w id).parameters < 2^256 := by
        rw [table]
        exact hw _
      rw [toNat_toB256', toNat_toB256', toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt hk,
        Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : idx < 2^256),
        Nat.mod_eq_of_lt (by omega : height < 2^256)] at answer
      exact adapter_d6_verify fork pins dep params hk hd hi hh bound answer

/-- The owner's acceptance on the state the vote read its row in, and, with the D6 runtimes
pinned there, the reference acceptance at the leaf. A valid D6 response implies a transaction
lane and an in-range leaf of the selected tree, even without assuming that this row is a
tree. -/
def D6Check (s : Sevm) (b : Devm) : Prop :=
  ∃ idx a, a.getStor = b.getStor ∧ CodeKept b a ∧
    let r := voter s a
    let p := profileWord (sto a s.currentTarget) r.id
    Accepts s a r.id p (Nat.toB256 r.material) (Nat.toB256 (signedDigest s a)) (Nat.toB256 idx)
      (Nat.toB256 r.height) (signature s) ∧
    (D6Pinned s a r.id p →
      D6Valid p r.material (signedDigest s a) idx r.height (signature s) ∧
      AcceptedLeaf s b idx ∧ nonce s + 1 < 2^256 ∧
      ∃ call, call.getStor = b.getStor ∧ NonceReply s call)

theorem signed_d6
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height ≤ 64) (run : Exec 0 s b (.ok d)) : D6Check s b := by
  obtain ⟨env,_,_,_,idx,width,rule,answer⟩ := signed image fresh fork sel run height
  obtain ⟨a,same,kept,gate,obs,yes⟩ := answer
  refine ⟨idx,a,same,kept,yes,fun pinned => ?_⟩
  have widths := rowView_widths s a (row s)
  have valid := d6_accepts fork pinned (fun _ => sto_lt ..) (rowView_material_lt s a (row s))
    (Hk_lt _) width (by unfold voter; have := widths.2.2.1; omega) yes
  obtain ⟨_,_,_,fheight,_⟩ := rowView_stored (s := s) (z := row s) same
  have hab : (voter s a).height = (voter s b).height := by
    unfold voter
    exact fheight
  rcases rule with ⟨zero,_⟩ | ⟨_,tx,lo,hi,eq⟩
  · exact (Nat.ne_of_gt valid.2.1 (hab.trans zero)).elim
  exact ⟨valid,⟨by have := env.kind; omega,lo,hi,eq,width,a,same,kept,gate,obs,yes⟩,
    env.nonceCheck tx⟩

/-- With the D6 runtimes pinned on the entry state (they keep their code through the calls
before the vote), successful validation verifies the leaf determined by the Safe nonce and
lane. -/
theorem signed_d6_pinned (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height ≤ 64) (run : Exec 0 s b (.ok d))
    (pins : D6Pinned s b (voter s b).id (profileWord (sto b s.currentTarget) (voter s b).id)) :
    let r := voter s b
    let idx := 2*(nonce s - r.start) + kind s
    (∃ a, a.getStor = b.getStor ∧ CodeKept b a ∧
      D6Valid (profileWord (sto b s.currentTarget) r.id) (voter s a).material (signedDigest s a) idx
        r.height (signature s)) ∧
      AcceptedLeaf s b idx ∧ nonce s + 1 < 2^256 ∧
      ∃ call, call.getStor = b.getStor ∧ NonceReply s call := by
  obtain ⟨idx,a,same,kept,_,check⟩ := signed_d6 image fresh fork sel height run
  have stor : sto a s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  obtain ⟨fid,_,_,fheight,_⟩ := rowView_stored (s := s) (z := row s) same
  have hid : (voter s a).id = (voter s b).id := by unfold voter; exact fid
  have hh : (voter s a).height = (voter s b).height := by unfold voter; exact fheight
  rw [stor, hid, hh] at check
  obtain ⟨valid,leaf,limit,call⟩ := check (pins.keep kept)
  rw [leaf.equation] at valid leaf
  exact ⟨⟨a,same,kept,valid⟩,leaf,limit,call⟩

end Blanc.Lift.FlatSafeOwner.Sign
