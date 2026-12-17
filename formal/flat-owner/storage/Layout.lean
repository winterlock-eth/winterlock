import Flat.Agile.Safety

/-! Interpretation of FlatSafeOwner storage at one queried row and profile.
Mapping slots and commitments are explicit parameters. Quantifying only
over queried keys avoids an injectivity premise on every Keccak input.

Creation stores one word. Until a write replaces them, era 1's plan, group
0's head, row 0 and row 0's history root are computed from the genesis key
in the member's code (`FlatOwner._genesis`). Built-in profiles come from
constants in `Profiles.sol` and are never stored in the profile table. -/
namespace Flat.Storage

open Agile Policy

set_option autoImplicit false

/-- Solidity counts bytes from the low end of the storage word. -/
structure Field where
  slot : Nat
  offset : Nat
  size : Nat

/-- Raw `_era`. Zero means era 1, see `eraOf`. -/
def era : Field := ⟨0, 0, 8⟩
/-- `_created`: the creation time, zero where there is no genesis. -/
def created : Field := ⟨0, 8, 8⟩
/-- `_rootWritten`: row 0 was written or deleted in era 1. -/
def rootWritten : Field := ⟨0, 16, 1⟩
/-- `_planHash`, meaningful once `_era` is nonzero. -/
def planHash : Field := ⟨1, 0, 32⟩
def groups : Field := ⟨2, 0, 32⟩
def rows : Field := ⟨3, 0, 32⟩
def profiles : Field := ⟨4, 0, 32⟩
/-- One word per profile ID: admission era and the permanent retirement flag. -/
def status : Field := ⟨5, 0, 32⟩
/-- `dated`: the dated history root by row ID. -/
def historyRoot : Field := ⟨6, 0, 32⟩

def headDigest : Field := ⟨0, 0, 32⟩
def headEpoch : Field := ⟨1, 0, 8⟩
def headWrites : Field := ⟨1, 8, 8⟩

/-! The five words of a stored row (`FlatOwner.Stored`). Word 4 holds the
profile ID only for a profile that is not built in. -/
def material : Field := ⟨0, 0, 32⟩
def rowStamp : Field := ⟨1, 0, 32⟩
def scope : Field := ⟨2, 0, 20⟩
def start : Field := ⟨2, 20, 8⟩
def height : Field := ⟨2, 28, 1⟩
def rights : Field := ⟨2, 29, 1⟩
/-- 1, 2 or 3 for a built-in profile, 0 otherwise (`Profiles.builtin`). -/
def builtin : Field := ⟨2, 30, 1⟩
def rowEra : Field := ⟨3, 0, 8⟩
def rowEpoch : Field := ⟨3, 8, 8⟩
def storedProfile : Field := ⟨4, 0, 32⟩

def statusAdmitted : Field := ⟨0, 0, 8⟩
def statusRetired : Field := ⟨0, 8, 1⟩

def adapter : Field := ⟨0, 0, 20⟩
def runtime : Field := ⟨1, 0, 32⟩
def dependency : Field := ⟨2, 0, 20⟩
def dependencyRuntime : Field := ⟨3, 0, 32⟩
def parameters : Field := ⟨4, 0, 32⟩
def oneTime : Field := ⟨5, 0, 1⟩

/-- Export the very constants used below for comparison with solc. The
names are the compiler's labels. -/
def layout : List (String × Field) := [
  ("_era", era), ("_created", created), ("_rootWritten", rootWritten), ("_planHash", planHash),
  ("groups", groups), ("rows", rows), ("profiles", profiles), ("status", status), ("dated", historyRoot),
  ("Head.digest", headDigest), ("Head.epoch", headEpoch), ("Head.writes", headWrites),
  ("Stored.material", material), ("Stored.stamp", rowStamp), ("Stored.scope", scope),
  ("Stored.start", start), ("Stored.height", height), ("Stored.rights", rights),
  ("Stored.builtin", builtin), ("Stored.era", rowEra), ("Stored.epoch", rowEpoch),
  ("Stored.profile", storedProfile),
  ("Status.admitted", statusAdmitted), ("Status.retired", statusRetired),
  ("Profile.adapter", adapter), ("Profile.runtime", runtime), ("Profile.dependency", dependency),
  ("Profile.dependencyRuntime", dependencyRuntime), ("Profile.parameters", parameters),
  ("Profile.oneTime", oneTime)]

abbrev Words := Nat → Nat

def Field.read (f : Field) (s : Words) : Nat :=
  s f.slot / 2 ^ (8 * f.offset) % 2 ^ (8 * f.size)

def atSlot (s : Words) (base : Nat) : Words := fun n => s ((base + n) % 2^256)

def rowId (r : Agile.Row) := r.group * 2^64 + r.id

theorem rowId_split (r : Agile.Row) (lo : r.id < 2^64) (hi : r.group < 2^64) :
    rowId r / 2^64 = r.group ∧ rowId r % 2^64 = r.id ∧ rowId r < 2^128 := by
  unfold rowId
  omega

/-- `era()`: the stored era, where zero means era 1. -/
def eraOf (s : Words) : Nat := if era.read s = 0 then 1 else era.read s

theorem eraOf_pos (s : Words) : 1 ≤ eraOf s := by
  unfold eraOf
  split <;> omega

theorem eraOf_stored (s : Words) (h : era.read s ≠ 0) : eraOf s = era.read s := by
  simp [eraOf, h]

/-- Slot 0 packs the era, the creation time and the row-0 flag. High padding is ignored. -/
theorem first_word (s : Words) (e t w pad : Nat) (he : e < 2^64) (ht : t < 2^64) (hw : w < 256)
    (packed : s 0 = e + t * 2^64 + w * 2^128 + pad * 2^136) :
    era.read s = e ∧ created.read s = t ∧ rootWritten.read s = w := by
  simp only [Field.read, era, created, rootWritten, Nat.reduceMul, Nat.reducePow]
  omega

/-- High padding is ignored. The same packing occurs at Head[1] and Stored[3]. -/
theorem counters (h r : Words) (a b pad : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hh : h 1 = a + b * 2^64 + pad * 2^128)
    (hr : r 3 = a + b * 2^64 + pad * 2^128) :
    headEpoch.read h = a ∧ headWrites.read h = b ∧ rowEra.read r = a ∧ rowEpoch.read r = b := by
  simp only [Field.read, headEpoch, headWrites, rowEra, rowEpoch, Nat.reduceMul, Nat.reducePow]
  omega

theorem key_fields (k : Words) (addr n h mask code pad : Nat)
    (ha : addr < 2^160) (hn : n < 2^64) (hh : h < 256) (hm : mask < 256) (hc : code < 256)
    (packed : k 2 = addr + n * 2^160 + h * 2^224 + mask * 2^232 + code * 2^240 + pad * 2^248) :
    scope.read k = addr ∧ start.read k = n ∧ height.read k = h ∧ rights.read k = mask ∧
      builtin.read k = code := by
  simp only [Field.read, scope, start, height, rights, builtin, Nat.reduceMul, Nat.reducePow]
  omega

theorem status_fields (w : Words) (a f pad : Nat) (ha : a < 2^64) (hf : f < 256)
    (packed : w 0 = a + f * 2^64 + pad * 2^72) :
    statusAdmitted.read w = a ∧ statusRetired.read w = f := by
  simp only [Field.read, statusAdmitted, statusRetired, Nat.reduceMul, Nat.reducePow]
  omega

/-! Built-in profiles (`Profiles.sol`). check-storage.py compares these
constants with contracts/flat-owner.json. -/

/-- `Profiles.LEAN_SPHINCS_F`, also the genesis profile. -/
def lsfId : Nat := 0x42db16e8a5ead64e15f7b2101cef65931abc4c8a63e39b9cfd393a7e00c792c1
/-- `Profiles.LEAN_SPHINCS_ORIGINAL`. -/
def originalId : Nat := 0xb2b1d08210a49d310e066a30f2bd10a0cd2dda24a4a2664bf8b0b0bc6eb6106f
/-- `Profiles.D6`. -/
def d6Id : Nat := 0xc777b4d3beb8e9a52b221b8b71e5926afbd69156442f9b5b25afdaae282d03e5

/-- `FlatOwner._genesisProfile`, which neither FlatMember nor FlatSafeOwner overrides. -/
def genesisId : Nat := lsfId

/-- `Profiles.builtin`. -/
def builtinCode (id : Nat) : Nat :=
  if id = lsfId then 1 else if id = originalId then 2 else if id = d6Id then 3 else 0

/-- `Profiles.builtinId`. Any code other than 1 and 2 names D6. -/
def builtinId (code : Nat) : Nat :=
  if code = 1 then lsfId else if code = 2 then originalId else d6Id

theorem builtinCode_lt (id : Nat) : builtinCode id < 4 := by
  unfold builtinCode
  split
  · decide
  split
  · decide
  split <;> decide

/-- A row stores a built-in profile's code and reads its ID back. -/
theorem builtin_roundtrip (id : Nat) :
    (if builtinCode id = 0 then id else builtinId (builtinCode id)) = id := by
  unfold builtinCode builtinId
  by_cases h1 : id = lsfId
  · subst h1; decide
  by_cases h2 : id = originalId
  · subst h2; decide
  by_cases h3 : id = d6Id
  · subst h3; decide
  simp [h1, h2, h3]

structure Profile where
  adapter : Nat
  runtime : Nat
  dependency : Nat
  dependencyRuntime : Nat
  parameters : Nat
  oneTime : Bool

/-- `Profiles.builtinProfile`. -/
def builtinProfile (code : Nat) : Profile :=
  if code = 1 then
    ⟨0x3C00d05906454bC75bf8bfB6FEA6cfc77321EBd7,
      0x13a90ba229534ee8f85e493bddb1b2eb9b9e71021afa92308689ee7951920731,
      0x065259C4799A415065184B1e4d622517859A2adf,
      0x60a94c675161265d45f3343d1dc0f9eae885633695bbbb2d7c27efc2a26a8579, 0, false⟩
  else if code = 2 then
    ⟨0xd604Cde5cEBc04013e14aD5049ae4B55137Ca14a,
      0x81d551abb16f3c638013d5ff2a83d1c924897cc84db20cd40a27feadbcdd7c75,
      0x94171e94b542C453012263770De59c395dF99B3c,
      0xd5d316add944c64a1fcacc5534229722cac85be76556b94e65378389d7400b9c, 0, false⟩
  else
    ⟨0x4EdBaE0EE33a2Aab814937d8715C73830B1D1fDD,
      0xa9d7dfa4944ae7b10a1334195603b52f882787190e565db7138b4cb883985eb0,
      0xE26788f72565bFf28a5Cc7a34a82585203E8e6d2,
      0xf3cdc181f1eec8eec7a5ae70f95d5a7ffa5cc950fa1b4958ebdc3d665f3a06c1, 0, true⟩

/-- The built-in profiles in code order, exported for check-storage.py. -/
def builtins : List (Nat × Nat × Profile) :=
  [1, 2, 3].map fun code => (code, builtinId code, builtinProfile code)

theorem genesis_builtin : builtinCode genesisId = 1 := by decide

/-- Slot hashes take the padded key followed by the mapping's slot.
Commitment functions are parameters for a fixed owner and chain. Registration
includes the ledger because an issuer can belong to a different group.
The member's code fixes the genesis key, and with it row 0's genesis stamp. -/
structure Codec where
  slot : Nat → Nat → Nat
  plan : Reconcile.Plan → Nat
  head : Nat → Local.Group → Nat
  stamp : Ledger → Agile.Row → Local.Group → Nat
  chain : Nat
  /-- `_genesisMaterial`: the 32 bytes after the proxy when the member's code
  is 77 bytes long, zero otherwise. -/
  genesis : Nat
  /-- Row 0's registration stamp in the genesis state (`FlatOwner._genesis`). -/
  genesisStamp : Nat

def firstPlan (v pk : Nat) : Reconcile.Plan := ⟨1, 0, 0, v, pk⟩

def firstKey (v pk : Nat) : Credential :=
  ⟨.reusable v pk, {manage := true, rotateSelf := true}⟩

def firstGroup (v pk : Nat) : Local.Group := ⟨0, [(0, some (firstKey v pk))]⟩

/-- `planHash()`: stored once a reset set the era, computed in era 1. -/
def planOf (c : Codec) (s : Words) : Nat :=
  if era.read s = 0 then c.plan (firstPlan genesisId c.genesis) else planHash.read s

theorem planOf_stored (c : Codec) (s : Words) (h : era.read s ≠ 0) :
    planOf c s = planHash.read s := by
  simp [planOf, h]

def groupWords (c : Codec) (s : Words) (g : Nat) :=
  atSlot s (c.slot g (c.slot (eraOf s) groups.slot))

def rowWords (c : Codec) (s : Words) (r : Agile.Row) :=
  atSlot s (c.slot (rowId r) rows.slot)

def statusWords (c : Codec) (s : Words) (id : Nat) :=
  atSlot s (c.slot id status.slot)

structure HeadView where
  digest : Nat
  epoch : Nat
  writes : Nat

/-- `_head(era(), g)`: group 0 of era 1 holds the genesis write while its
stored head is all zero after creation. -/
def headAt (c : Codec) (s : Words) (g : Nat) : HeadView :=
  let h := groupWords c s g
  if eraOf s = 1 ∧ g = 0 ∧ headWrites.read h = 0 ∧ headEpoch.read h = 0 ∧ created.read s ≠ 0 then
    ⟨c.head 0 (firstGroup genesisId c.genesis), 0, 1⟩
  else ⟨headDigest.read h, headEpoch.read h, headWrites.read h⟩

/-- The genesis head's epoch is 0, as stored. -/
theorem headAt_epoch (c : Codec) (s : Words) (g : Nat) :
    (headAt c s g).epoch = headEpoch.read (groupWords c s g) := by
  unfold headAt
  dsimp only
  split
  · rename_i h
    exact h.2.2.2.1.symm
  · rfl

/-- The descriptor a stored profile ID uses (`_profile`). -/
def tableProfile (c : Codec) (s : Words) (id : Nat) : Profile :=
  let p := atSlot s (c.slot id profiles.slot)
  ⟨adapter.read p, runtime.read p, dependency.read p, dependencyRuntime.read p,
    parameters.read p, decide (oneTime.read p ≠ 0)⟩

/-- `_profile` and `profileOf`: built-in profiles come from code. -/
def profileOf (c : Codec) (s : Words) (id : Nat) : Profile :=
  if builtinCode id ≠ 0 then builtinProfile (builtinCode id) else tableProfile c s id

/-- `_admitted` and the retirement flag. The genesis profile is admitted in
era 1 without a stored word. -/
def phase (c : Codec) (s : Words) (id : Nat) : Phase :=
  let w := statusWords c s id
  if statusRetired.read w ≠ 0 then .retired
  else if statusAdmitted.read w = eraOf s ∨ (eraOf s = 1 ∧ id = genesisId) then .enabled
  else .fresh

theorem ban (c : Codec) (s : Words) (id : Nat)
    (tombstone : statusRetired.read (statusWords c s id) ≠ 0) :
    phase c s id = .retired := by
  simp [phase, tombstone]

/-- After a reset, or for any profile but the genesis one, an older
admission tag leaves the profile inactive. -/
theorem inactive_after_reset (c : Codec) (s : Words) (id : Nat)
    (old : statusAdmitted.read (statusWords c s id) < eraOf s)
    (later : 1 < eraOf s ∨ id ≠ genesisId) : phase c s id ≠ .enabled := by
  unfold phase
  dsimp only
  split
  · simp
  · have no : ¬ (statusAdmitted.read (statusWords c s id) = eraOf s ∨ (eraOf s = 1 ∧ id = genesisId)) := by
      omega
    simp [no]

/-- The profile ID a stored row names (`FlatOwner._load`). -/
def profileId (k : Words) : Nat :=
  if builtin.read k = 0 then storedProfile.read k else builtinId (builtin.read k)

/-- `_store` writes the built-in code and the profile word only for other profiles. -/
theorem profileId_stored (k : Words) (p : Nat) (code : builtin.read k = builtinCode p)
    (word : builtinCode p = 0 → storedProfile.read k = p) : profileId k = p := by
  have back := builtin_roundtrip p
  unfold profileId
  rw [code]
  by_cases h : builtinCode p = 0
  · rw [ite_eq_left h, word h]
  · rw [ite_eq_right h] at back ⊢
    exact back

def credential (chain : Nat) (k : Words) : Credential :=
  let m := rights.read k
  let addr := scope.read k
  let key := if height.read k = 0 then Key.reusable (profileId k) (material.read k)
    else Key.wots (profileId k) (material.read k) (start.read k) (height.read k)
  ⟨key, {
    manage := m.testBit 0, rotateSelf := m.testBit 1, issueTree := m.testBit 2,
    tx := m.testBit 3, msg := m.testBit 4, recover := m.testBit 5,
    scope := if addr = 0 then .all else .one ⟨chain, addr⟩}⟩

/-- `_genesisRow`: row 0 of era 1 until it is first written or deleted. -/
def genesisRow (s : Words) (r : Agile.Row) : Prop :=
  r.group = 0 ∧ r.id = 0 ∧ eraOf s = 1 ∧ rootWritten.read s = 0

instance (s : Words) (r : Agile.Row) : Decidable (genesisRow s r) := by
  unfold genesisRow
  infer_instance

/-- The era and epoch that `rowAt` loads before its freshness test. Without a
genesis, the genesis row reads as the empty row. -/
def rowTag (c : Codec) (s : Words) (r : Agile.Row) : Nat × Nat :=
  if genesisRow s r then (if created.read s = 0 then (0, 0) else (1, 0))
  else (rowEra.read (rowWords c s r), rowEpoch.read (rowWords c s r))

/-- Use the two freshness comparisons from rowAt. An old row may still
occupy its storage slots after reset or group retirement. The epoch is
compared with the stored head, as rowAt does. -/
def live (c : Codec) (s : Words) (r : Agile.Row) : Option (Credential × Nat) :=
  let h := groupWords c s r.group
  if (rowTag c s r).1 = eraOf s ∧ (rowTag c s r).2 = headEpoch.read h then
    if genesisRow s r then some (firstKey genesisId c.genesis, c.genesisStamp)
    else some (credential c.chain (rowWords c s r), rowStamp.read (rowWords c s r))
  else none

theorem live_stored (c : Codec) (s : Words) (r : Agile.Row) (stored : ¬ genesisRow s r) :
    live c s r =
      if rowEra.read (rowWords c s r) = eraOf s ∧
          rowEpoch.read (rowWords c s r) = headEpoch.read (groupWords c s r.group) then
        some (credential c.chain (rowWords c s r), rowStamp.read (rowWords c s r))
      else none := by
  simp only [live, rowTag, ite_eq_right stored]

theorem genesis_live (c : Codec) (s : Words) (r : Agile.Row) (g : genesisRow s r)
    (time : created.read s ≠ 0) (epoch : headEpoch.read (groupWords c s r.group) = 0) :
    live c s r = some (firstKey genesisId c.genesis, c.genesisStamp) := by
  have one : eraOf s = 1 := g.2.2.1
  simp [live, rowTag, ite_eq_left g, time, one, epoch]

/-- Slot 0 and the row's era and epoch word fix the loaded tag. -/
theorem tag_kept (c : Codec) (s t : Words) (r : Agile.Row)
    (same : t 0 = s 0) (kept : rowWords c t r 3 = rowWords c s r 3) :
    rowTag c t r = rowTag c s r := by
  have e : eraOf t = eraOf s := by
    unfold eraOf
    rw [show era.read t = era.read s by simp only [Field.read, era, same]]
  have w : rootWritten.read t = rootWritten.read s := by simp only [Field.read, rootWritten, same]
  have k : created.read t = created.read s := by simp only [Field.read, created, same]
  have re : rowEra.read (rowWords c t r) = rowEra.read (rowWords c s r) := by
    simp only [Field.read, rowEra, kept]
  have rp : rowEpoch.read (rowWords c t r) = rowEpoch.read (rowWords c s r) := by
    simp only [Field.read, rowEpoch, kept]
  simp only [rowTag, genesisRow, e, w, k, re, rp]

theorem stale (c : Codec) (s : Words) (r : Agile.Row)
    (mismatch : (rowTag c s r).1 ≠ eraOf s ∨
      (rowTag c s r).2 ≠ headEpoch.read (groupWords c s r.group)) :
    live c s r = none := by
  rcases mismatch with h | h <;> simp [live, h]

/-- At every old row in the retired group the head advances past the
loaded epoch. The row can be from any prior retirement in this era. -/
theorem retire_invalidates (c : Codec) (s t : Words) (r : Agile.Row)
    (old : (rowTag c s r).2 ≤ headEpoch.read (groupWords c s r.group))
    (same : t 0 = s 0) (kept : rowWords c t r 3 = rowWords c s r 3)
    (advance : headEpoch.read (groupWords c t r.group) = headEpoch.read (groupWords c s r.group) + 1) :
    live c t r = none := by
  apply stale
  right
  rw [tag_kept c s t r same kept, advance]
  omega

/-- A reset moves past era 1, so even the genesis row loads its stored word. -/
theorem reset_invalidates (c : Codec) (s t : Words) (r : Agile.Row)
    (old : rowEra.read (rowWords c s r) ≤ eraOf s)
    (kept : rowWords c t r 3 = rowWords c s r 3)
    (advance : eraOf s < eraOf t) : live c t r = none := by
  have stored : ¬ genesisRow t r := by
    have := eraOf_pos s
    intro g
    have := g.2.2.1
    omega
  apply stale
  left
  have same : rowEra.read (rowWords c t r) = rowEra.read (rowWords c s r) := by
    simp only [Field.read, rowEra, kept]
  simp only [rowTag, ite_eq_right stored, same]
  omega

/-- The row's packed tag stays unchanged while the head or era changes.
Use distinct concrete slots to exercise both lemmas on a previously live row.
Equality of the entire offset function would freeze the whole store. -/
theorem invalidation_witness :
    ∃ (c : Codec) (s t u : Words) (r : Agile.Row),
      (live c s r).isSome = true ∧
      rowWords c t r 3 = rowWords c s r 3 ∧ rowWords c u r 3 = rowWords c s r 3 ∧
      live c t r = none ∧ live c u r = none := by
  let c : Codec := ⟨fun _ slot => if slot = 2 then 20 else if slot = 20 then 40 else 60,
    fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, 1, 0, 0⟩
  let r : Agile.Row := ⟨1, 0⟩
  let s : Words := fun n => if n = 0 then 1 else if n = 41 then 2 + 2^64
    else if n = 63 then 1 + 2 * 2^64 else 0
  let t : Words := fun n => if n = 41 then 3 else s n
  let u : Words := fun n => if n = 0 then 2 else s n
  exact ⟨c, s, t, u, r, (by decide +revert +kernel), rfl, rfl,
    retire_invalidates c s t r (by decide +revert +kernel) rfl rfl (by decide +revert +kernel),
    reset_invalidates c s u r (by decide +revert +kernel) rfl (by decide +revert +kernel)⟩

/-- The mask and scope conditions checked at installation translate to
the model's transaction-only credential on this particular chain. -/
theorem tree_permission (chain : Nat) (k : Words) (boundScope : scope.read k ≠ 0)
    (tree : height.read k ≠ 0) (mask : rights.read k = 8) :
    credential chain k = ⟨.wots (profileId k) (material.read k) (start.read k) (height.read k),
      payment ⟨chain,scope.read k⟩⟩ := by
  simp only [credential, mask, ite_eq_right boundScope, ite_eq_right tree]
  rfl

theorem recovery_permission (chain : Nat) (k : Words) (global : scope.read k = 0)
    (ordinary : height.read k = 0) (mask : rights.read k = 32) :
    credential chain k = ⟨.reusable (profileId k) (material.read k),recoveryOnly⟩ := by
  simp only [credential, mask, global, ordinary, ite_true]
  rfl

/-- At each in-scope row and well-named profile, the packed image agrees
with the history model. Hash collisions, finite bounds, profile code and
the canonical form of installed keys are separate obligations. The head's
epoch is the stored one (`headAt_epoch`); its digest and write count are
the computed genesis head where `_head` supplies it. -/
structure RepAt (c : Codec) (s : Words) (m : Agile.State) (r : Agile.Row) (v : Scheme) : Prop where
  generation : eraOf s = m.ledger.current.base.era.height
  plan : planOf c s = c.plan m.ledger.current.base.era
  groupEpoch : headEpoch.read (groupWords c s r.group) = (m.ledger.current.base.book r.group).epoch
  writes : (headAt c s r.group).writes = (m.ledger.current.base.book r.group).writes.length
  digest : (headAt c s r.group).digest = c.head r.group (m.ledger.current.base.book r.group)
  credential : live c s r = (Agile.row m r).map (fun (k,g) => (k,c.stamp m.ledger r g))
  catalog : phase c s (ident v) = m.catalog v
  kindOf : m.catalog v = .enabled → (profileOf c s (ident v)).oneTime = kind v

theorem live_registration {c : Codec} {s : Words} {m : Agile.State} {r : Agile.Row}
    {v : Scheme} {k : Credential} {stamp : Nat} (rep : RepAt c s m r v)
    (found : live c s r = some (k, stamp)) :
    ∃ g, Agile.row m r = some (k,g) ∧ c.stamp m.ledger r g = stamp := by
  rw [rep.credential] at found
  obtain ⟨⟨k',g⟩,h,he⟩ := Option.map_eq_some_iff.mp found
  simp only [Prod.mk.injEq] at he
  exact ⟨g,he.1 ▸ h,he.2⟩

theorem manager_from_storage {c : Codec} {s : Words} {m : Agile.State} {r : Agile.Row}
    {e : Agile.Env} {k : Credential} {stamp : Nat}
    (rep : RepAt c s m r (scheme k.key))
    (found : live c s r = some (k, stamp)) (manages : k.rights.manage = true)
    (global : k.rights.scope = .all) (reusable : kind (scheme k.key) = false)
    (enabled : phase c s (ident (scheme k.key)) = .enabled) (code : present e (scheme k.key) = true) :
    Agile.manager e m r = true := by
  obtain ⟨g,h,_⟩ := live_registration rep found
  rw [rep.catalog] at enabled
  simp [Agile.manager, h, manages, global, reusable, active, enabled, code]

/-- At the target of an authorized configure call, enabling writes the
current era and retiring sets the permanent flag. Other IDs keep their
status word. A disabled verifier can still be banned. -/
theorem configure_catalog {c : Codec} {s t : Words} {m : Agile.State} {r : Agile.Row}
    {q : Scheme} {order : Order} (rep : RepAt c s m r q)
    (named : ident q = ident order.target → q = order.target)
    (same : era.read t = era.read s)
    (noBan : ident q = ident order.target → statusRetired.read (statusWords c s (ident q)) = 0)
    (flag : statusRetired.read (statusWords c t (ident q)) =
      if ident q = ident order.target ∧ order.action = .retire then 1
      else statusRetired.read (statusWords c s (ident q)))
    (tag : statusAdmitted.read (statusWords c t (ident q)) =
      if ident q = ident order.target ∧ order.action = .enable then eraOf s
      else statusAdmitted.read (statusWords c s (ident q))) :
    phase c t (ident q) = toggle m.catalog order q := by
  have sameEra : eraOf t = eraOf s := by simp only [eraOf, same]
  unfold toggle
  rw [← rep.catalog]
  simp only [phase, flag, tag, sameEra]
  by_cases h : ident q = ident order.target
  · have clear := noBan h
    rw [ite_eq_left (named h)]
    simp only [clear]
    cases ho : order.action <;> simp [h, switchPhase]
  · have different : q ≠ order.target := fun eq => h (congrArg ident eq)
    simp [h, different]

/-- One step of reset bookkeeping. A successor admission is tagged with
the new generation. Every other admission lies at or below the old era,
and the retired flag is untouched, including for previously absent IDs.
The genesis profile's implicit admission ends with era 1. -/
theorem reset_catalog {c : Codec} {s t : Words} {m : Agile.State} {r : Agile.Row}
    {q next : Scheme} (rep : RepAt c s m r q)
    (named : ident q = ident next → q = next)
    (bounded : statusAdmitted.read (statusWords c s (ident q)) ≤ eraOf s)
    (advance : eraOf s < eraOf t)
    (prior : statusRetired.read (statusWords c t (ident q)) =
      statusRetired.read (statusWords c s (ident q)))
    (tag : statusAdmitted.read (statusWords c t (ident q)) =
      if ident q = ident next then eraOf t else statusAdmitted.read (statusWords c s (ident q))) :
    phase c t (ident q) = afterReset m.catalog next q := by
  have same : q = next ↔ ident q = ident next := ⟨fun h => by rw [h], named⟩
  have old := Nat.ne_of_lt (Nat.lt_of_le_of_lt bounded advance)
  have later : eraOf t ≠ 1 := by have := eraOf_pos s; omega
  unfold afterReset
  rw [← rep.catalog]
  simp only [phase, prior, tag, only, same]
  by_cases banSet : statusRetired.read (statusWords c s (ident q)) ≠ 0
  · simp [banSet]
  · simp only [ite_eq_right banSet]
    have noTombstone : (if statusAdmitted.read (statusWords c s (ident q)) = eraOf s ∨
        (eraOf s = 1 ∧ ident q = genesisId) then Phase.enabled else Phase.fresh) ≠ .retired := by
      split <;> decide
    rw [ite_eq_right noTombstone]
    by_cases h : ident q = ident next
    · simp [h]
    · simp [h, old, later]

theorem initial_row (v pk : Nat) (r : Agile.Row) :
    Agile.row (Agile.initial (firstPlan v pk)) r =
      if r.group = 0 ∧ r.id = 0 then some (firstKey v pk, firstGroup v pk) else none := by
  by_cases hg : r.group = 0 <;> by_cases hi : r.id = 0 <;>
    simp [Agile.row, Agile.initial, beginAt, Recovery.idle, Reconcile.clean, Local.bootstrap,
      Local.Group.get, Local.Group.put, Local.lookup, firstPlan, firstKey, firstGroup, hg, hi]

/-- Raw postcondition required of the constructor at the queried keys.
Creation writes only slot 0: era 0 (read as era 1), a nonzero creation time
and row 0 not yet written. The built-in genesis profile leaves the profile
table and status words empty. Everything else at era 1 is computed from
the genesis key. The constructor execution and non-aliasing needed to
establish these reads are outside this lemma. Commitments remain abstract;
`origin` ties the codec's genesis stamp to its stamp function. -/
structure BootstrapReads (c : Codec) (s : Words) (r : Agile.Row) (q : Scheme) : Prop where
  first : ∃ time, 0 < time ∧ time < 2^64 ∧ s 0 = time * 2^64
  empty : c.head r.group ⟨0,[]⟩ = 0
  digest : groupWords c s r.group 0 % 2^256 = 0
  head : groupWords c s r.group 1 = 0
  row : rowWords c s r 3 = 0
  admittedAt : statusWords c s (ident q) 0 = 0
  origin : c.stamp (beginAt (firstPlan genesisId c.genesis)) ⟨0,0⟩ (firstGroup genesisId c.genesis) =
    c.genesisStamp

theorem bootstrap_word {c : Codec} {s : Words} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s r q) :
    era.read s = 0 ∧ eraOf s = 1 ∧ created.read s ≠ 0 ∧ rootWritten.read s = 0 := by
  obtain ⟨time, pos, lt, eq⟩ := b.first
  have f := first_word s 0 time 0 0 (by decide) lt (by decide) (by rw [eq]; omega)
  refine ⟨f.1, ?_, by omega, f.2.2⟩
  simp [eraOf, f.1]

theorem bootstrap_live {c : Codec} {s : Words} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s r q) :
    live c s r = (Agile.row (Agile.initial (firstPlan genesisId c.genesis)) r).map
      (fun (k,g) => (k,c.stamp (beginAt (firstPlan genesisId c.genesis)) r g)) := by
  rw [initial_row]
  obtain ⟨_, one, time, unwritten⟩ := bootstrap_word b
  have eg : headEpoch.read (groupWords c s r.group) = 0 := by
    simp [Field.read, headEpoch, b.head]
  by_cases h : r.group = 0 ∧ r.id = 0
  · have g : genesisRow s r := ⟨h.1, h.2, one, unwritten⟩
    rw [genesis_live c s r g time eg, ite_eq_left h]
    obtain ⟨r1, r2⟩ := r
    simp only at h
    obtain ⟨rfl, rfl⟩ := h
    simp [b.origin]
  · have g : ¬ genesisRow s r := fun g => h ⟨g.1, g.2.1⟩
    rw [live_stored c s r g, ite_eq_right h]
    simp [Field.read, rowEra, b.row, one]

/-- The profile identifier includes the one-time flag. Once an identifier
has been assigned to the root, we only compare it with its reusable name. -/
theorem bootstrap_rep {c : Codec} {s : Words} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s r q) (named : ident q = genesisId → q = .reusable genesisId) :
    RepAt c s (Agile.initial (firstPlan genesisId c.genesis)) r q := by
  obtain ⟨zero, one, time, _⟩ := bootstrap_word b
  have book : ((Agile.initial (firstPlan genesisId c.genesis)).ledger.current.base.book r.group) =
      if r.group = 0 then firstGroup genesisId c.genesis else ⟨0,[]⟩ := by rfl
  have rawEpoch : headEpoch.read (groupWords c s r.group) = 0 := by
    simp [Field.read, headEpoch, b.head]
  have rawWrites : headWrites.read (groupWords c s r.group) = 0 := by
    simp [Field.read, headWrites, b.head]
  have rawDigest : headDigest.read (groupWords c s r.group) = 0 := by
    simp only [Field.read, headDigest, Nat.reduceMul, Nat.reducePow, Nat.pow_zero, Nat.div_one]
    exact b.digest
  have head : headAt c s r.group =
      if r.group = 0 then ⟨c.head 0 (firstGroup genesisId c.genesis), 0, 1⟩ else ⟨0, 0, 0⟩ := by
    by_cases hg : r.group = 0
    · rw [hg] at rawWrites rawEpoch ⊢
      simp [headAt, one, rawWrites, rawEpoch, time]
    · simp [headAt, hg, rawWrites, rawEpoch, rawDigest]
  refine ⟨one, ?_, ?_, ?_, ?_, bootstrap_live b, ?_, ?_⟩
  · change planOf c s = c.plan (firstPlan genesisId c.genesis)
    simp [planOf, zero]
  · rw [book, rawEpoch]
    split <;> rfl
  · rw [book, head]
    split <;> rfl
  · rw [book, head]
    split
    · rename_i hg
      rw [hg]
    · exact b.empty.symm
  · change phase c s (ident q) = only (.reusable genesisId) q
    have sameName : q = Scheme.reusable genesisId ↔ ident q = genesisId :=
      ⟨fun h => by rw [h]; rfl, named⟩
    have w : statusAdmitted.read (statusWords c s (ident q)) = 0 ∧
        statusRetired.read (statusWords c s (ident q)) = 0 := by
      simp [Field.read, statusAdmitted, statusRetired, b.admittedAt]
    simp only [phase, w, one, only, sameName]
    by_cases h : ident q = genesisId <;> simp [h]
  · change only (.reusable genesisId) q = .enabled → _
    intro eq
    have h : q = Scheme.reusable genesisId := by
      by_cases hn : q = Scheme.reusable genesisId
      · exact hn
      simp [only, hn] at eq
    rw [h]
    change (profileOf c s genesisId).oneTime = false
    simp [profileOf, genesis_builtin, builtinProfile]

/-- A proof about a trace can collect the rows and profile IDs it reads.
This predicate is suitable for a curried state relation once a Jaune world
is projected onto the member's storage words. It is intentionally partial. -/
def Rep (c : Codec) (reads : Agile.Row → Scheme → Prop) (s : Words) (m : Agile.State) : Prop :=
  ∀ r q, reads r q → RepAt c s m r q

theorem bootstrap {c : Codec} {s : Words} {reads : Agile.Row → Scheme → Prop}
    (b : ∀ r q, reads r q → BootstrapReads c s r q)
    (named : ∀ r q, reads r q → ident q = genesisId → q = .reusable genesisId) :
    Rep c reads s (Agile.initial (firstPlan genesisId c.genesis)) :=
  fun r q h => bootstrap_rep (b r q h) (named r q h)

/-- `historyRoot(row)`: the stored dated root, computed for the genesis row
from the creation time. `date` is `Registration.date`. Consult only for a
live row, as the contract says. -/
def historyAt (c : Codec) (date : Nat → Nat → Nat → Nat) (s : Words) (r : Agile.Row) : Nat :=
  if genesisRow s r then (if created.read s = 0 then 0 else date 0 c.genesisStamp (created.read s))
  else s (c.slot (rowId r) historyRoot.slot) % 2^256

end Flat.Storage
