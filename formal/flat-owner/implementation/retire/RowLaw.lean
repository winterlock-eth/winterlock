import FlatV.RetireAuthority
import FlatV.PresenceEnvironment

/-! Interpret `rowAt` with the storage codec: the row the bytecode loads is the layout's
`live` row, the computed genesis row included. Profile observation remains a separate law. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {e : Agile.Env}

/-- The codec names the genesis key the member's code carries, row 0's genesis stamp and
the genesis plan's hash (creation's codec gives the last two by unfolding).
The key is nonzero: the constructor (`_announce`) reverts on material 0. -/
structure GenesisOf (s : Sevm) (b : Devm) (c : Codec) : Prop where
  key : genesisMaterial s b = c.genesis
  stamp : genesisStampOf s c.genesis = c.genesisStamp
  plan : c.plan (firstPlan genesisId c.genesis) = genesisPlanOf c.genesis
  nonzero : c.genesis ≠ 0

/-- A step that keeps every nonempty code keeps the member's genesis key. -/
theorem GenesisOf.keep {a : Devm} (g : GenesisOf s b c)
    (code : ∀ x, (b.getCode x).toList ≠ [] → a.getCode x = b.getCode x) : GenesisOf s a c := by
  refine ⟨?_, g.stamp, g.plan, g.nonzero⟩
  have ne : genesisMaterial s b ≠ 0 := by
    rw [g.key]
    exact g.nonzero
  have size : (selfCode s b).size % 2^256 = 77 := by
    by_cases h : (selfCode s b).size % 2^256 = 77
    · exact h
    · exact absurd (by unfold genesisMaterial; rw [ite_eq_right h]) ne
  have nonempty : (selfCode s b).toList ≠ [] := by
    intro h
    have len := ByteArray.size_eq_length_toList (selfCode s b)
    rw [h, List.length_nil] at len
    rw [len] at size
    exact absurd size (by decide)
  have same : selfCode s a = selfCode s b := code _ nonempty
  rw [← g.key]
  unfold genesisMaterial
  rw [same]

def keyMaterial : Key → Nat
  | .reusable _ k | .wots _ k .. => k

theorem keyMaterial_genesis (v pk : Nat) : keyMaterial (firstKey v pk).key = pk := rfl

theorem manage_bit (n : Nat) :
    Nat.toB256 1 &&& Nat.toB256 n ≠ 0 ↔ n.testBit 0 = true := by
  have mask (k : Nat) : 1 &&& k = k % 2 := by
    rw [Nat.and_comm]
    exact and_low_mask k 1
  rw [Nat.testBit_zero,decide_eq_true_eq]
  onorm
  rw [mask]
  omega

theorem words_mod (s : Sevm) (b : Devm) (i : Nat) : words s b (i % 2^256) = words s b i := by
  simp only [words, sto, toB256_mod]

/-- `rowAt(z)` and the layout's `live` agree on every field the owner reads. The genesis row
needs the codec's genesis key and stamp to be the ones in the member's code. -/
theorem row_corresponds {z : Nat} (hash : c.slot = mapSlot)
    (key : genesisMaterial s b = c.genesis) (origin : genesisStampOf s c.genesis = c.genesisStamp)
    (id : rowId r = z) (group : r.group = z / 2^64) (hz : z < 2^128) :
    let x := rowView s b z
    match live c (words s b) r with
    | none => x = blank
    | some (k,stamp) => x.id = Agile.ident (scheme k.key) ∧ x.rights.testBit 0 = k.rights.manage ∧
        x.stamp = stamp ∧ x.material = keyMaterial k.key ∧
          (Agile.kind (scheme k.key) = false → x.height = 0) := by
  have hid : r.id = z % 2^64 := by
    unfold rowId at id
    omega
  have hzz : z % 2^128 = z := Nat.mod_eq_of_lt hz
  have hg : z / 2^64 % 2^64 = r.group := by omega
  simp only [Nat.reducePow] at hzz hg hid
  have hera := eraOf_words s b
  have hera' : eraOf (sto b s.currentTarget) = eraWord (sto b s.currentTarget) := eraOf_words s b
  have ew := eraWord_pos (sto b s.currentTarget)
  have hepoch : headEpoch.read (groupWords c (words s b) r.group) = storedEpoch (sto b s.currentTarget) z := by
    simp only [headEpoch, Field.read, groupWords, groups, hash, atOffset, hera]
    simp only [storedEpoch, headSlot, words, Nat.reducePow, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.reduceMul, hg]
  have hgen : genesisRow (words s b) r ↔ genesisFlag (sto b s.currentTarget) z (eraWord (sto b s.currentTarget)) := by
    have ew2 : eraWord (sto b s.currentTarget) % 18446744073709551616 = eraWord (sto b s.currentTarget) :=
      Nat.mod_eq_of_lt ew.2
    simp only [genesisRow, genesisFlag, rootWritten, Field.read, words, hera', Nat.reducePow,
      Nat.reduceMul, hzz, ew2]
    constructor
    · rintro ⟨a1,a2,a3,a4⟩
      refine ⟨?_,a3,a4⟩
      unfold rowId at id
      omega
    · rintro ⟨a1,a3,a4⟩
      refine ⟨?_,?_,a3,a4⟩ <;> omega
  have hcr : created.read (words s b) = createdWord (sto b s.currentTarget) := by
    simp only [created, Field.read, createdWord, words, Nat.reducePow, Nat.reduceMul]
  dsimp only
  by_cases g : genesisRow (words s b) r
  · have gf := hgen.mp g
    have one : eraWord (sto b s.currentTarget) = 1 := by
      have := gf.2.1
      have ew2 : eraWord (sto b s.currentTarget) % 2^64 = eraWord (sto b s.currentTarget) :=
        Nat.mod_eq_of_lt ew.2
      rw [ew2] at this
      exact this
    have gf1 : genesisFlag (sto b s.currentTarget) z 1 := one ▸ gf
    by_cases cr : createdWord (sto b s.currentTarget) = 0
    · have none : live c (words s b) r = none := by
        apply stale
        left
        simp only [rowTag, ite_eq_left g, hcr, cr, ↓reduceIte, hera, one]
        decide
      rw [none]
      simp only [rowView, rawRow, one, ite_eq_left gf1, cr, ↓reduceIte]
      split <;> rfl
    by_cases ep : storedEpoch (sto b s.currentTarget) z = 0
    · rw [genesis_live c (words s b) r g (by rw [hcr]; exact cr) (by rw [hepoch]; exact ep)]
      have view : rowView s b z = genesisData s b := by
        simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr, ep]
        rw [ite_eq_left]
        simp only [genesisData]
        decide
      rw [view]
      simp only [genesisData, firstKey, scheme, Agile.ident, Agile.kind, keyMaterial, key, origin, genesisId]
      decide
    · have none : live c (words s b) r = none := by
        apply stale
        right
        simp only [rowTag, ite_eq_left g, hcr, ite_eq_right cr, hepoch]
        exact Ne.symm ep
      rw [none]
      simp only [rowView, rawRow, one, ite_eq_left gf1, ite_eq_right cr]
      rw [ite_eq_right]
      intro h
      simp only [genesisData] at h
      exact ep (by omega)
  · have gf : ¬ genesisFlag (sto b s.currentTarget) z (eraWord (sto b s.currentTarget)) := fun h => g (hgen.mpr h)
    have rw3 : ∀ i, rowWords c (words s b) r i = sto b s.currentTarget (mapSlot z 3 + i) := by
      intro i
      simp only [rowWords, hash, rows, id]
      exact atOffset s b _ i
    have smod (i : Nat) : sto b s.currentTarget i % 2^256 = sto b s.currentTarget i :=
      Nat.mod_eq_of_lt (sto_lt ..)
    have field (f : Field) : f.read (rowWords c (words s b) r) =
        sto b s.currentTarget (mapSlot z 3 + f.slot) / 2 ^ (8 * f.offset) % 2 ^ (8 * f.size) := by
      simp only [Field.read, rw3]
    have hz' : z % 2^128 = z := Nat.mod_eq_of_lt hz
    have view : rowView s b z = (let x := loadData (sto b s.currentTarget) (mapSlot z 3)
        if x.era % 2^64 = eraWord (sto b s.currentTarget) ∧ x.epoch % 2^64 = storedEpoch (sto b s.currentTarget) z
        then x else blank) := by
      simp only [rowView, rawRow, ite_eq_right gf, hz']
    have hE : rowEra.read (rowWords c (words s b) r) =
        (loadData (sto b s.currentTarget) (mapSlot z 3)).era % 2^64 := by
      rw [field]
      simp only [rowEra, loadData, Nat.mod_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have hP : rowEpoch.read (rowWords c (words s b) r) =
        (loadData (sto b s.currentTarget) (mapSlot z 3)).epoch % 2^64 := by
      rw [field]
      simp only [rowEpoch, loadData, Nat.mod_mod, Nat.reduceMul]
    by_cases t : rowEra.read (rowWords c (words s b) r) = eraOf (words s b) ∧
        rowEpoch.read (rowWords c (words s b) r) = headEpoch.read (groupWords c (words s b) r.group)
    · rw [live_stored c (words s b) r g, ite_eq_left t]
      have t' : (loadData (sto b s.currentTarget) (mapSlot z 3)).era % 2^64 = eraWord (sto b s.currentTarget) ∧
          (loadData (sto b s.currentTarget) (mapSlot z 3)).epoch % 2^64 = storedEpoch (sto b s.currentTarget) z := by
        rw [← hE, ← hP, ← hera, ← hepoch]
        exact t
      dsimp only
      rw [view]
      dsimp only
      rw [ite_eq_left t']
      have hB : builtin.read (rowWords c (words s b) r) =
          sto b s.currentTarget (mapSlot z 3 + 2) / 2^240 % 256 := by
        rw [field]; rfl
      have hSP : storedProfile.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 4) := by
        rw [field]
        simp only [storedProfile, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hM : material.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3) := by
        rw [field]
        simp only [material, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]
        exact smod _
      have hS : rowStamp.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 1) := by
        rw [field]
        simp only [rowStamp, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
        exact smod _
      have hR : rights.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^232 % 256 := by
        rw [field]; rfl
      have hH : height.read (rowWords c (words s b) r) = sto b s.currentTarget (mapSlot z 3 + 2) / 2^224 % 256 := by
        rw [field]; rfl
      have idk : Agile.ident (scheme (credential c.chain (rowWords c (words s b) r)).key) =
          profileId (rowWords c (words s b) r) := by
        unfold credential
        dsimp only
        split <;> rfl
      have matk : keyMaterial (credential c.chain (rowWords c (words s b) r)).key =
          material.read (rowWords c (words s b) r) := by
        unfold credential
        dsimp only
        split <;> rfl
      have kindk : Agile.kind (scheme (credential c.chain (rowWords c (words s b) r)).key) = false →
          height.read (rowWords c (words s b) r) = 0 := by
        unfold credential
        dsimp only
        split
        · intro _
          assumption
        · intro h
          simp [scheme, Agile.kind] at h
      have manage : (credential c.chain (rowWords c (words s b) r)).rights.manage =
          (rights.read (rowWords c (words s b) r)).testBit 0 := by
        unfold credential
        rfl
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [idk]
        unfold profileId
        rw [hB, hSP]
        rfl
      · rw [manage, hR]
        rfl
      · rw [hS]
        rfl
      · rw [matk, hM]
        rfl
      · intro k0
        have h0 := kindk k0
        rw [hH] at h0
        exact h0
    · rw [live_stored c (words s b) r g, ite_eq_right t]
      dsimp only
      rw [view]
      dsimp only
      rw [ite_eq_right]
      intro t'
      apply t
      rw [hE, hP, hera, hepoch]
      exact t'

def ProfileLaw (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop :=
  ∀ v, (rowView s i.state (rowId r)).id = Agile.ident v → Observed s i.state (Agile.ident v) →
    (profileOf c (words s b) (Agile.ident v)).oneTime = Agile.kind v →
    Agile.present e v = true

theorem read_law {i : Inspection s b r} (_fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (hz : rowId r < 2^128) (hg : r.group = rowId r / 2^64)
    (genesis : GenesisOf s b c) (observe : ProfileLaw c e i) : ReadLaw c e i := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp rfl hg hz
  dsimp only at corr
  refine ⟨hash,?_,observe⟩
  dsimp only
  rw [rowView_state i.same]
  cases h : live c (words s b) r with
  | none =>
    rw [h] at corr
    dsimp only
    rw [corr]
    rfl
  | some pair =>
    obtain ⟨k,stamp⟩ := pair
    rw [h] at corr
    dsimp only
    obtain ⟨prof,rights,_,_⟩ := corr
    refine ⟨?_,prof⟩
    rw [← rights, Nat.testBit_zero]
    simp only [decide_eq_true_eq]

/-- The inspected row's profile in the storage layout. -/
def inspectedProfile (c : Codec) (i : Inspection s b r) :=
  profileOf c (words s b) (rowView s i.state (rowId r)).id

/-- The environment assumptions for the inspected profile only. -/
def ProfileEnvironment (c : Codec) (e : Agile.Env) (i : Inspection s b r) : Prop :=
  ProfileEnvironmentAt e i.state (rowView s i.state (rowId r)).id (inspectedProfile c i)

theorem profile_law {i : Inspection s b r} (fork : CoveredFork s.benvStat.fork)
    (hash : c.slot = mapSlot) (env : ProfileEnvironment c e i) : ProfileLaw c e i := by
  intro v id obs kind
  have same : words s i.state = words s b := by
    unfold words
    rw [sto_state i.same]
  rw [← id] at obs kind
  unfold ProfileEnvironment inspectedProfile at env
  rw [← same] at env kind
  exact observed_law fork hash env obs v id kind

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.row_corresponds
#print axioms Blanc.Lift.FlatSafeOwner.read_law
#print axioms Blanc.Lift.FlatSafeOwner.profile_law
