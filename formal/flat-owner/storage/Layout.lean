import Flat.Agile.Safety

/-! Interpretation of FlatSafeOwner storage at one queried row and profile.
Mapping slots and commitments are explicit parameters. Quantifying only
over queried keys avoids an injectivity premise on every Keccak input. -/
namespace Flat.Storage

open Agile Policy

set_option autoImplicit false

/-- Solidity counts bytes from the low end of the storage word. -/
structure Field where
  slot : Nat
  offset : Nat
  size : Nat

def era : Field := ⟨0, 0, 8⟩
def planHash : Field := ⟨1, 0, 32⟩
def groups : Field := ⟨2, 0, 32⟩
def rows : Field := ⟨3, 0, 32⟩
def profiles : Field := ⟨4, 0, 32⟩
def admitted : Field := ⟨5, 0, 32⟩
def retired : Field := ⟨6, 0, 32⟩
def historyRoot : Field := ⟨7, 0, 32⟩

def headDigest : Field := ⟨0, 0, 32⟩
def headEpoch : Field := ⟨1, 0, 8⟩
def headWrites : Field := ⟨1, 8, 8⟩

def rowKey : Field := ⟨0, 0, 96⟩
def rowStamp : Field := ⟨3, 0, 32⟩
def rowEra : Field := ⟨4, 0, 8⟩
def rowEpoch : Field := ⟨4, 8, 8⟩

def profile : Field := ⟨0, 0, 32⟩
def material : Field := ⟨1, 0, 32⟩
def scope : Field := ⟨2, 0, 20⟩
def start : Field := ⟨2, 20, 8⟩
def height : Field := ⟨2, 28, 1⟩
def rights : Field := ⟨2, 29, 1⟩

def adapter : Field := ⟨0, 0, 20⟩
def runtime : Field := ⟨1, 0, 32⟩
def dependency : Field := ⟨2, 0, 20⟩
def dependencyRuntime : Field := ⟨3, 0, 32⟩
def parameters : Field := ⟨4, 0, 32⟩
def oneTime : Field := ⟨5, 0, 1⟩

/-- Export the very constants used below for comparison with solc. -/
def layout : List (String × Field) := [
  ("era", era), ("planHash", planHash), ("groups", groups), ("rows", rows),
  ("profiles", profiles), ("admitted", admitted), ("retired", retired), ("historyRoot", historyRoot),
  ("Head.digest", headDigest), ("Head.epoch", headEpoch), ("Head.writes", headWrites),
  ("Row.key", rowKey), ("Row.stamp", rowStamp), ("Row.era", rowEra), ("Row.epoch", rowEpoch),
  ("Key.profile", profile), ("Key.material", material), ("Key.scope", scope),
  ("Key.start", start), ("Key.height", height), ("Key.rights", rights),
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

/-- High padding is ignored. The same packing occurs at Head[1] and Row[4]. -/
theorem counters (h r : Words) (a b pad : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (hh : h 1 = a + b * 2^64 + pad * 2^128)
    (hr : r 4 = a + b * 2^64 + pad * 2^128) :
    headEpoch.read h = a ∧ headWrites.read h = b ∧ rowEra.read r = a ∧ rowEpoch.read r = b := by
  simp only [Field.read, headEpoch, headWrites, rowEra, rowEpoch, Nat.reduceMul, Nat.reducePow]
  omega

theorem key_fields (k : Words) (addr n h mask pad : Nat)
    (ha : addr < 2^160) (hn : n < 2^64) (hh : h < 256) (hm : mask < 256)
    (packed : k 2 = addr + n * 2^160 + h * 2^224 + mask * 2^232 + pad * 2^240) :
    scope.read k = addr ∧ start.read k = n ∧ height.read k = h ∧ rights.read k = mask := by
  simp only [Field.read, scope, start, height, rights, Nat.reduceMul, Nat.reducePow]
  omega

/-- Slot hashes take the padded key followed by the mapping's slot.
Commitment functions are parameters for a fixed owner and chain. Registration
includes the ledger because an issuer can belong to a different group. -/
structure Codec where
  slot : Nat → Nat → Nat
  plan : Reconcile.Plan → Nat
  head : Nat → Local.Group → Nat
  stamp : Ledger → Agile.Row → Local.Group → Nat
  chain : Nat

def groupWords (c : Codec) (s : Words) (g : Nat) :=
  atSlot s (c.slot g (c.slot (era.read s) groups.slot))

def rowWords (c : Codec) (s : Words) (r : Agile.Row) :=
  atSlot s (c.slot (rowId r) rows.slot)

structure Profile where
  adapter : Nat
  runtime : Nat
  dependency : Nat
  dependencyRuntime : Nat
  parameters : Nat
  oneTime : Bool

def profileOf (c : Codec) (s : Words) (id : Nat) : Profile :=
  let p := atSlot s (c.slot id profiles.slot)
  ⟨adapter.read p, runtime.read p, dependency.read p, dependencyRuntime.read p,
    parameters.read p, decide (oneTime.read p ≠ 0)⟩

def phase (c : Codec) (s : Words) (id : Nat) : Phase :=
  if s (c.slot id retired.slot) % 256 ≠ 0 then .retired
  else if s (c.slot id admitted.slot) % 2^64 = era.read s then .enabled else .fresh

theorem ban (c : Codec) (s : Words) (id : Nat) (tombstone : s (c.slot id retired.slot) % 256 ≠ 0) :
    phase c s id = .retired := by
  simp [phase, tombstone]

theorem inactive_after_reset (c : Codec) (s : Words) (id : Nat)
    (old : s (c.slot id admitted.slot) % 2^64 < era.read s) : phase c s id ≠ .enabled := by
  unfold phase
  split
  · simp
  · rw [ite_eq_right (Nat.ne_of_lt old)]
    simp

def credential (chain : Nat) (k : Words) : Credential :=
  let m := rights.read k
  let addr := scope.read k
  let key := if height.read k = 0 then Key.reusable (profile.read k) (material.read k)
    else Key.wots (profile.read k) (material.read k) (start.read k) (height.read k)
  ⟨key, {
    manage := m.testBit 0, rotateSelf := m.testBit 1, issueTree := m.testBit 2,
    tx := m.testBit 3, msg := m.testBit 4, recover := m.testBit 5,
    scope := if addr = 0 then .all else .one ⟨chain, addr⟩}⟩

/-- Use the two freshness comparisons from rowAt. An old row may still
occupy all five storage slots after reset or group retirement. -/
def live (c : Codec) (s : Words) (r : Agile.Row) : Option (Credential × Nat) :=
  let w := rowWords c s r
  let h := groupWords c s r.group
  if rowEra.read w = era.read s ∧ rowEpoch.read w = headEpoch.read h then
    some (credential c.chain (atSlot w rowKey.slot), rowStamp.read w)
  else none

theorem stale (c : Codec) (s : Words) (r : Agile.Row)
    (mismatch : rowEra.read (rowWords c s r) ≠ era.read s ∨
      rowEpoch.read (rowWords c s r) ≠ headEpoch.read (groupWords c s r.group)) :
    live c s r = none := by
  rcases mismatch with h | h <;> simp [live,h]

/-- At every old row in the retired group the head advances past the
stored epoch. The row can be from any prior retirement in this era. -/
theorem retire_invalidates (c : Codec) (s t : Words) (r : Agile.Row)
    (old : rowEpoch.read (rowWords c s r) ≤ headEpoch.read (groupWords c s r.group))
    (kept : rowWords c t r 4 = rowWords c s r 4)
    (advance : headEpoch.read (groupWords c t r.group) = headEpoch.read (groupWords c s r.group) + 1) :
    live c t r = none := by
  apply stale
  right
  have same : rowEpoch.read (rowWords c t r) = rowEpoch.read (rowWords c s r) := by
    simp only [Field.read, rowEpoch, kept]
  rw [same, advance]
  omega

theorem reset_invalidates (c : Codec) (s t : Words) (r : Agile.Row)
    (old : rowEra.read (rowWords c s r) ≤ era.read s)
    (kept : rowWords c t r 4 = rowWords c s r 4)
    (advance : era.read s < era.read t) : live c t r = none := by
  apply stale
  left
  have same : rowEra.read (rowWords c t r) = rowEra.read (rowWords c s r) := by
    simp only [Field.read, rowEra, kept]
  rw [same]
  omega

/-- The row's packed tag stays unchanged while the head or era changes.
Use distinct concrete slots to exercise both lemmas on a previously live row.
Equality of the entire offset function would freeze the whole store. -/
theorem invalidation_witness :
    ∃ (c : Codec) (s t u : Words) (r : Agile.Row),
      (live c s r).isSome = true ∧
      rowWords c t r 4 = rowWords c s r 4 ∧ rowWords c u r 4 = rowWords c s r 4 ∧
      live c t r = none ∧ live c u r = none := by
  let c : Codec := ⟨fun _ slot => if slot = 2 then 20 else if slot = 20 then 40 else 60,
    fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, 1⟩
  let r : Agile.Row := ⟨0, 0⟩
  let s : Words := fun n => if n = 0 then 1 else if n = 41 then 2 + 2^64
    else if n = 64 then 1 + 2 * 2^64 else 0
  let t : Words := fun n => if n = 41 then 3 else s n
  let u : Words := fun n => if n = 0 then 2 else s n
  exact ⟨c, s, t, u, r, (by decide +revert +kernel), rfl, rfl,
    retire_invalidates c s t r (by decide +revert +kernel) rfl (by decide +revert +kernel),
    reset_invalidates c s u r (by decide +revert +kernel) rfl (by decide +revert +kernel)⟩

/-- The mask and scope conditions checked at installation translate to
the model's transaction-only credential on this particular chain. -/
theorem tree_permission (chain : Nat) (k : Words) (boundScope : scope.read k ≠ 0)
    (tree : height.read k ≠ 0) (mask : rights.read k = 8) :
    credential chain k = ⟨.wots (profile.read k) (material.read k) (start.read k) (height.read k),
      payment ⟨chain,scope.read k⟩⟩ := by
  simp only [credential, mask, ite_eq_right boundScope, ite_eq_right tree]
  rfl

theorem recovery_permission (chain : Nat) (k : Words) (global : scope.read k = 0)
    (ordinary : height.read k = 0) (mask : rights.read k = 32) :
    credential chain k = ⟨.reusable (profile.read k) (material.read k),recoveryOnly⟩ := by
  simp only [credential, mask, global, ordinary, ite_true]
  rfl

/-- At each in-scope row and well-named profile, the packed image agrees
with the history model. Hash collisions, finite bounds, profile code and
the canonical form of installed keys are separate obligations. -/
structure RepAt (c : Codec) (s : Words) (m : Agile.State) (r : Agile.Row) (v : Scheme) : Prop where
  generation : era.read s = m.ledger.current.base.era.height
  plan : planHash.read s = c.plan m.ledger.current.base.era
  groupEpoch : headEpoch.read (groupWords c s r.group) = (m.ledger.current.base.book r.group).epoch
  writes : headWrites.read (groupWords c s r.group) = (m.ledger.current.base.book r.group).writes.length
  digest : headDigest.read (groupWords c s r.group) = c.head r.group (m.ledger.current.base.book r.group)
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
admission and retirement words. A disabled verifier can still be banned. -/
theorem configure_catalog {c : Codec} {s t : Words} {m : Agile.State} {r : Agile.Row}
    {q : Scheme} {order : Order} (rep : RepAt c s m r q)
    (named : ident q = ident order.target → q = order.target)
    (same : era.read t = era.read s)
    (noBan : ident q = ident order.target → s (c.slot (ident q) retired.slot) % 256 = 0)
    (flag : t (c.slot (ident q) retired.slot) % 256 =
      if ident q = ident order.target ∧ order.action = .retire then 1
      else s (c.slot (ident q) retired.slot) % 256)
    (tag : t (c.slot (ident q) admitted.slot) % 2^64 =
      if ident q = ident order.target ∧ order.action = .enable then era.read s
      else s (c.slot (ident q) admitted.slot) % 2^64) :
    phase c t (ident q) = toggle m.catalog order q := by
  unfold toggle
  rw [← rep.catalog]
  simp only [phase, flag, tag, same]
  by_cases h : ident q = ident order.target
  · have clear := noBan h
    rw [ite_eq_left (named h)]
    simp only [clear]
    cases ho : order.action <;> simp [h, switchPhase]
  · have different : q ≠ order.target := fun eq => h (congrArg ident eq)
    simp [h, different]

/-- One step of reset bookkeeping. A successor admission is tagged with
the new generation. Every other admission lies at or below the old era,
and the retired flag is untouched, including for previously absent IDs. -/
theorem reset_catalog {c : Codec} {s t : Words} {m : Agile.State} {r : Agile.Row}
    {q next : Scheme} (rep : RepAt c s m r q)
    (named : ident q = ident next → q = next)
    (bounded : s (c.slot (ident q) admitted.slot) % 2^64 ≤ era.read s)
    (advance : era.read s < era.read t)
    (prior : t (c.slot (ident q) retired.slot) = s (c.slot (ident q) retired.slot))
    (tag : t (c.slot (ident q) admitted.slot) % 2^64 =
      if ident q = ident next then era.read t else s (c.slot (ident q) admitted.slot) % 2^64) :
    phase c t (ident q) = afterReset m.catalog next q := by
  have same : q = next ↔ ident q = ident next := ⟨fun h => by rw [h], named⟩
  have old := Nat.ne_of_lt (Nat.lt_of_le_of_lt bounded advance)
  unfold afterReset
  rw [← rep.catalog]
  simp only [phase, prior, tag, only, same]
  by_cases banSet : s (c.slot (ident q) retired.slot) % 256 ≠ 0
  · simp [banSet]
  · simp only [ite_eq_right banSet]
    have noTombstone : (if s (c.slot (ident q) admitted.slot) % 2^64 = era.read s
        then Phase.enabled else Phase.fresh) ≠ .retired := by split <;> decide
    rw [ite_eq_right noTombstone]
    by_cases h : ident q = ident next
    · simp [h]
    · simp only [ite_eq_right h, ite_eq_right old]

def firstPlan (v pk : Nat) : Reconcile.Plan := ⟨1, 0, 0, v, pk⟩

def firstKey (v pk : Nat) : Credential :=
  ⟨.reusable v pk, {manage := true, rotateSelf := true}⟩

def firstGroup (v pk : Nat) : Local.Group := ⟨0, [(0, some (firstKey v pk))]⟩

/-- Raw postcondition required of the constructor. The queried slots for r
and q must have these values after deployment. Only the manager is written.
The constructor execution and non-aliasing needed to establish these reads
are outside this lemma. All three commitments remain abstract. -/
structure BootstrapReads (c : Codec) (s : Words) (v pk : Nat) (r : Agile.Row) (q : Scheme) : Prop where
  generation : s 0 = 1
  plan : s 1 % 2^256 = c.plan (firstPlan v pk)
  empty : c.head r.group ⟨0,[]⟩ = 0
  digest : groupWords c s r.group 0 % 2^256 =
    if r.group = 0 then c.head r.group (firstGroup v pk) else 0
  head : groupWords c s r.group 1 = if r.group = 0 then 2^64 else 0
  row : rowWords c s r 4 = if r.group = 0 ∧ r.id = 0 then 1 else 0
  root : r.group = 0 → r.id = 0 →
    rowWords c s r 0 % 2^256 = v ∧ rowWords c s r 1 % 2^256 = pk ∧
    rowWords c s r 2 = 3 * 2^232 ∧
    rowWords c s r 3 % 2^256 = c.stamp (beginAt (firstPlan v pk)) r (firstGroup v pk)
  admittedAt : s (c.slot (ident q) 5) = if ident q = v then 1 else 0
  noBan : s (c.slot (ident q) 6) = 0
  reusable : ident q = v → atSlot s (c.slot (ident q) 4) 5 = 0

theorem initial_row (v pk : Nat) (r : Agile.Row) :
    Agile.row (Agile.initial (firstPlan v pk)) r =
      if r.group = 0 ∧ r.id = 0 then some (firstKey v pk, firstGroup v pk) else none := by
  by_cases hg : r.group = 0 <;> by_cases hi : r.id = 0 <;>
    simp [Agile.row, Agile.initial, beginAt, Recovery.idle, Reconcile.clean, Local.bootstrap,
      Local.Group.get, Local.Group.put, Local.lookup, firstPlan, firstKey, firstGroup, hg, hi]

theorem bootstrap_key {c : Codec} {s : Words} {v pk : Nat} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s v pk r q) (hg : r.group = 0) (hi : r.id = 0) :
    credential c.chain (atSlot (rowWords c s r) rowKey.slot) = firstKey v pk := by
  obtain ⟨hv,hpk,packed,_⟩ := b.root hg hi
  simp only [credential, Field.read, atSlot, rowKey, scope, profile, material, height, rights,
    Nat.reduceMul, Nat.reducePow, Nat.zero_add, Nat.reduceMod, Nat.div_one, hv, hpk, packed]
  rfl

theorem bootstrap_live {c : Codec} {s : Words} {v pk : Nat} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s v pk r q) :
    live c s r = (Agile.row (Agile.initial (firstPlan v pk)) r).map
      (fun (k,g) => (k,c.stamp (beginAt (firstPlan v pk)) r g)) := by
  rw [initial_row]
  have eg : headEpoch.read (groupWords c s r.group) = 0 := by
    simp [Field.read, headEpoch, b.head]
    split <;> decide
  by_cases h : r.group = 0 ∧ r.id = 0
  · have key := bootstrap_key b h.1 h.2
    have stamp := (b.root h.1 h.2).2.2.2
    simp only [live, eg, key]
    simp [Field.read, rowEra, rowEpoch, era, rowStamp, b.row, b.generation, h, stamp]
  · simp [live, Field.read, rowEra, rowEpoch, era, b.row, b.generation, h]

/-- The profile identifier includes the one-time flag. Once an identifier
has been assigned to the root, we only compare it with its reusable name. -/
theorem bootstrap_rep {c : Codec} {s : Words} {v pk : Nat} {r : Agile.Row} {q : Scheme}
    (b : BootstrapReads c s v pk r q) (named : ident q = v → q = .reusable v) :
    RepAt c s (Agile.initial (firstPlan v pk)) r q := by
  have generation : era.read s = 1 := by simp [Field.read, era, b.generation]
  have book : ((Agile.initial (firstPlan v pk)).ledger.current.base.book r.group) =
      if r.group = 0 then firstGroup v pk else ⟨0,[]⟩ := by rfl
  refine ⟨generation, ?_, ?_, ?_, ?_, bootstrap_live b, ?_, ?_⟩
  · change planHash.read s = c.plan (firstPlan v pk)
    simpa [planHash, Field.read] using b.plan
  · rw [book]
    simp [headEpoch, Field.read, b.head]
    split <;> rfl
  · rw [book]
    simp [headWrites, Field.read, b.head]
    split <;> rfl
  · rw [book]
    simp only [headDigest, Field.read, Nat.reduceMul, Nat.reducePow, Nat.div_one, b.digest]
    split
    · rfl
    · exact b.empty.symm
  · change phase c s (ident q) = only (.reusable v) q
    have same : q = Scheme.reusable v ↔ ident q = v :=
      ⟨fun h => by rw [h]; rfl, named⟩
    simp only [phase, retired, admitted, b.noBan, b.admittedAt, generation, only, same]
    by_cases h : ident q = v <;> simp [h]
  · change only (.reusable v) q = .enabled → _
    intro eq
    have h : q = Scheme.reusable v := by
      by_cases hn : q = Scheme.reusable v
      · exact hn
      simp [only, hn] at eq
    have hr := b.reusable (by rw [h]; rfl)
    simp only [profileOf, profiles, oneTime, Field.read, hr]
    rw [h]
    rfl

/-- A proof about a trace can collect the rows and profile IDs it reads.
This predicate is suitable for a curried state relation once a Jaune world
is projected onto the member's storage words. It is intentionally partial. -/
def Rep (c : Codec) (reads : Agile.Row → Scheme → Prop) (s : Words) (m : Agile.State) : Prop :=
  ∀ r q, reads r q → RepAt c s m r q

theorem bootstrap {c : Codec} {s : Words} {v pk : Nat} {reads : Agile.Row → Scheme → Prop}
    (b : ∀ r q, reads r q → BootstrapReads c s v pk r q)
    (named : ∀ r q, reads r q → ident q = v → q = .reusable v) :
    Rep c reads s (Agile.initial (firstPlan v pk)) :=
  fun r q h => bootstrap_rep (b r q h) (named r q h)

end Flat.Storage
