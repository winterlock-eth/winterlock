import FlatV.RetireManager
import FlatV.RetireRows
import FlatV.GenesisMaterial

/-! The survivor check after the head stores. `_manager(z)` reads a few storage
words, the member's own code (its genesis key) and the code of the profile's
verifier; when those words are apart from the two head words the retirement
writes, and the code of every account that had code is kept, the answer is the
same as before the call. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b u : Devm}

/-- What `_manager(z)` reads: the era word, the five row words, the epoch of
the row's group, the admission word and six profile words of its key, the
member's own code and, for a built-in profile, the pinned verifier's code. -/
structure ManagerReads (s : Sevm) (b : Devm) (z : Nat) (keep : Nat → Prop) : Prop where
  era : keep 0
  row : ∀ i, i < 5 → keep (mapSlot (z % 2^128) 3 + i)
  head : keep (headSlot (eraWord (sto b s.currentTarget)) (z / 2^64 % 2^64) + 1)
  admission : keep (mapSlot (rowView s b z).id 5)
  profile : ∀ i, i < 6 → keep (mapSlot (rowView s b z).id 4 + i)
  self : (selfCode s b).toList ≠ []
  pinned : builtinCode (rowView s b z).id ≠ 0 →
    (b.getCode (Nat.toB256 (builtinProfile (builtinCode (rowView s b z).id)).dependency).toAdr).toList ≠ []

/-- The manager's reads are apart from the two head words at `slot`. -/
abbrev Untouched (s : Sevm) (b : Devm) (z slot : Nat) := ManagerReads s b z (Apart slot)

theorem nonempty_of_size {c : ByteArray} (h : c.size % 2^256 ≠ 0) : c.toList ≠ [] := by
  intro e
  apply h
  rw [ByteArray.size_eq_length_toList, e]
  rfl

theorem extHash_kept {x : Adr} (ne : (b.getCode x).toList ≠ []) (e : u.getCode x = b.getCode x) :
    extHash u x = extHash b x := by
  have sz : (b.getCode x).size ≠ 0 := by
    intro z
    apply ne
    rw [ByteArray.size_eq_length_toList] at z
    exact List.eq_nil_of_length_eq_zero z
  have nb : ¬ (b.getAcct x).Empty := fun h => sz h.1
  have nu : ¬ (u.getAcct x).Empty := fun h => sz (by
    have z : (u.getCode x).size = 0 := h.1
    rw [e] at z
    exact z)
  unfold extHash
  rw [ite_eq_right nu, ite_eq_right nb, e]

theorem plain_kept {x : Adr} (p : Plain b x) (code : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) :
    Plain u x ∧ extHash u x = extHash b x := by
  have ne := nonempty_of_size p.1
  have e := code x ne
  refine ⟨?_, extHash_kept ne e⟩
  unfold Plain
  rw [e]
  exact p

theorem Manager.of_frame {z : Nat} {keep : Nat → Prop} (hz : z < 2^256) (mgr : Manager s b (Nat.toB256 z))
    (reads : ManagerReads s b z keep)
    (same : ∀ i, keep i → sto u s.currentTarget i = sto b s.currentTarget i)
    (code : ∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) :
    Manager s u (Nat.toB256 z) := by
  have nat : (Nat.toB256 z).toNat = z := by rw [toNat_toB256', Nat.mod_eq_of_lt hz]
  unfold Manager at mgr ⊢
  rw [nat] at mgr ⊢
  have gm : genesisMaterial s u = genesisMaterial s b := by
    unfold genesisMaterial selfCode
    rw [code _ reads.self]
  have e0 := same 0 reads.era
  have hk (i : Nat) (h : i < 5) := same _ (reads.row i h)
  have k0 := hk 0 (by decide)
  rw [Nat.add_zero] at k0
  have era : eraWord (sto u s.currentTarget) = eraWord (sto b s.currentTarget) := by
    unfold eraWord
    rw [e0]
  have epoch : storedEpoch (sto u s.currentTarget) z = storedEpoch (sto b s.currentTarget) z := by
    unfold storedEpoch
    rw [era, same _ reads.head]
  have raw : rawRow s u z = rawRow s b z := by
    unfold rawRow genesisFlag genesisData loadData createdWord
    simp only [era, e0, gm, k0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide)]
  have row : rowView s u z = rowView s b z := by
    unfold rowView
    simp only [raw, era, epoch]
  rw [row]
  obtain ⟨bit, gate, obs⟩ := mgr
  have adm := same _ reads.admission
  refine ⟨bit, ⟨?_, ?_⟩, ?_⟩
  · have g := gate.admitted
    unfold admittedFlag at g ⊢
    rw [adm, era]
    exact g
  · rw [adm]
    exact gate.unretired
  · have prof : profileWord (sto u s.currentTarget) (rowView s b z).id =
        profileWord (sto b s.currentTarget) (rowView s b z).id := by
      unfold profileWord tableAt
      split
      · rfl
      · have p0 := same _ (reads.profile 0 (by decide))
        rw [Nat.add_zero] at p0
        rw [p0, same _ (reads.profile 1 (by decide)), same _ (reads.profile 2 (by decide)),
          same _ (reads.profile 3 (by decide)), same _ (reads.profile 4 (by decide)),
          same _ (reads.profile 5 (by decide))]
    unfold Observed at obs ⊢
    rw [prof]
    unfold PresentFor ProfilePresent at obs ⊢
    rcases obs with ⟨bc, h⟩ | ⟨bc, ad, ah, dep⟩
    · refine Or.inl ⟨bc, ?_⟩
      have q : profileWord (sto b s.currentTarget) (rowView s b z).id =
          builtinProfile (builtinCode (rowView s b z).id) := by
        unfold profileWord
        rw [ite_eq_left bc]
      rw [q] at h ⊢
      have ne := reads.pinned bc
      rw [extHash_kept ne (code _ ne)]
      exact h
    · obtain ⟨pa, ea⟩ := plain_kept ad code
      refine Or.inr ⟨bc, pa, by rw [ea]; exact ah, ?_⟩
      rcases dep with absent | ⟨nz, pd, hd⟩
      · exact Or.inl absent
      · obtain ⟨pd', ed⟩ := plain_kept pd code
        exact Or.inr ⟨nz, pd', by rw [ed]; exact hd⟩

end Blanc.Lift.FlatSafeOwner.Live
