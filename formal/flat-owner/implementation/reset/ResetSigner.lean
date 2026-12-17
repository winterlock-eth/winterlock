import FlatV.ResetModel

/-! The issuer of a successful reset in model terms: its book row may release (manager
or recovery-only), its key is reusable and differs from the successor's, the plan's era
is higher, and both digests the bytecode signs are the model's digests of the consent. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {v : Scheme}
    {k : Credential} {g : Local.Group}

structure Signer (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State)
    (k : Credential) (g : Local.Group) : Prop where
  release : k.rights.canRelease = true
  reusable : Agile.kind (scheme k.key) = false
  distinct : k.key ≠ (plan s).key
  profile : (rowView s b (cdw s 4)).id = Agile.ident (scheme k.key)
  material : (rowView s b (cdw s 4)).material = keyMaterial k.key
  height : (rowView s b (cdw s 4)).height = 0
  advance : m.ledger.current.base.era.height < (plan s).height
  digest : ∀ role deadline, resetHash s b role deadline = modelDigest s c m g role deadline

theorem reusable_of_release (valid : k.valid = true) (permit : k.rights.canRelease = true) :
    Agile.kind (scheme k.key) = false := by
  obtain ⟨key,r⟩ := k
  cases key with
  | reusable => rfl
  | wots =>
    cases hs : r.scope <;> simp [Credential.valid,hs,Credential.treeFor] at valid
    obtain ⟨_,rights⟩ := valid
    subst r
    simp [Rights.canRelease,payment] at permit

/-- `_canRelease`: the stored mask is exactly recovery, or the row manages. The book's
credential then releases. -/
theorem can_release (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (signer : cdw s 4 < 2^128)
    (rep : RepAt c (words s b) m (actor s) v) (row : Agile.row m (actor s) = some (k,g))
    (power : Power s b) : k.rights.canRelease = true := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  have found := rep.credential
  simp only [row,Option.map_some] at found
  unfold Rights.canRelease
  rcases power with r32 | mgr
  · have raw : (rawRow s b (cdw s 4)).rights = 32 := by
      unfold rowView at r32
      dsimp only at r32
      split at r32
      · exact r32
      · simp [blank] at r32
    have stored : rights.read (rowWords c (words s b) (actor s)) = 32 := by
      unfold rawRow at raw
      dsimp only at raw
      split at raw
      · split at raw <;> simp [blank, genesisData] at raw
      · have hz : cdw s 4 % 2^128 = cdw s 4 := Nat.mod_eq_of_lt signer
        simp only [hz, loadData] at raw
        simp only [rights, Field.read, rowWords, rows, hash, rowId_actor]
        rw [atOffset s b]
        exact raw
    by_cases gr : genesisRow (words s b) (actor s)
    · simp only [live, ite_eq_left gr] at found
      split at found
      · rw [← (Prod.mk.inj (Option.some.inj found)).1]
        rfl
      · cases found
    · rw [live_stored _ _ _ gr] at found
      split at found
      · rw [← (Prod.mk.inj (Option.some.inj found)).1]
        simp only [credential, stored, Bool.or_eq_true]
        exact Or.inr (by decide)
      · cases found
  · have b0 : (rowView s b (cdw s 4)).rights % 2 = 1 := by
      have := mgr.1
      have hz : cdw s 4 % 2^256 = cdw s 4 := Nat.mod_eq_of_lt (by omega)
      rwa [toNat_toB256', hz] at this
    have man : k.rights.manage = true := by
      rw [← corr.2.1, Nat.testBit_zero, decide_eq_true_eq]
      exact b0
    simp [man]

/-- A successful release requires a recovery-only row or a live manager. Reachability
rules out a payment-only tree. -/
theorem signer (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (gh : GenesisHead c)
    (src : RepAt c (words s b) m (actor s) v)
    (history : ∃ p, Agile.Run (domain s) (Agile.initial p) m) (auth : Authorized s b) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl auth.signer
  dsimp only at corr
  cases found : Agile.row m (actor s) with
  | none =>
    simp only [src.credential,found,Option.map_none] at corr
    have power := auth.power
    rcases power with r32 | mgr
    · rw [corr] at r32
      exact absurd r32 (by decide)
    · have := mgr.1
      have hz : cdw s 4 % 2^256 = cdw s 4 := Nat.mod_eq_of_lt (by have := auth.signer; omega)
      rw [toNat_toB256', hz, corr] at this
      exact absurd this (by decide)
  | some pair =>
    obtain ⟨k,g⟩ := pair
    simp only [src.credential,found,Option.map_some] at corr
    obtain ⟨id,_,_,material,height⟩ := corr
    obtain ⟨_,h⟩ := history
    have valid := Agile.registered h (actor s).group (actor s).id k g found
    have release := can_release hash genesis auth.signer src found auth.power
    have reuse := reusable_of_release valid release
    refine ⟨k,g,rfl,release,reuse,?_,id,material,height reuse,?_,
      fun role deadline => digest_law hash genesis gh auth.signer src found role deadline⟩
    · intro same
      have d := auth.guarded.distinct
      rw [id, material, same] at d
      simp [plan, Flat.Reconcile.Plan.key, scheme, Agile.ident, keyMaterial] at d
    · have step := auth.guarded.step
      rw [← src.generation, eraOf_words]
      exact step.1

end Blanc.Lift.FlatSafeOwner.Reset
