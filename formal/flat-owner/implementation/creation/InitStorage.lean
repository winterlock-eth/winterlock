import FlatV.InitPath
import Flat.Store.Genesis

/-! The storage boundary of creation. The constructor writes slot 0 and
nothing else, so the member's storage words afterwards are the creation time
in slot 0 and zero elsewhere. Read through the layout, they are the model's
`Flat.Genesis.creation`, whose computed genesis equals the genesis the
previous constructor stored; and every query apart from slot 0 reads the
represented initial book. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash dateHash)
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {s : Sevm} {b d : Devm} {pk : Nat}

/-- Slot 0 after creation: era 0 (read as era 1), `_created` the block time
modulo 2^64, row 0 not yet written. -/
def createdWord (s : Sevm) : Nat := s.benvStat.time.toNat % 2^64 * 2^64

/-- The complete storage of the member after creation. -/
def Written (s : Sevm) (d : Devm) : Prop :=
  ∀ j, sto d s.currentTarget j = if j % 2^256 = 0 then createdWord s else 0

/-- On an empty store, the constructor's storage is exactly one word. -/
theorem written (out : Constructed s b d pk) (empty : ∀ j, sto b s.currentTarget j = 0) : Written s d := by
  intro j
  rw [out.storage j]
  split
  · rfl
  · exact empty j

theorem slot_zero (w : Written s d) : sto d s.currentTarget 0 = createdWord s := by
  rw [w 0, if_pos (Nat.zero_mod _)]

/-- The packed fields of slot 0 are those of `Flat.Genesis.creation` at the block time. -/
theorem first_fields (w : Written s d) :
    era.read (sto d s.currentTarget) = (Genesis.creation s.benvStat.time.toNat).era ∧
      created.read (sto d s.currentTarget) = (Genesis.creation s.benvStat.time.toNat).created ∧
      rootWritten.read (sto d s.currentTarget) = 0 ∧ (Genesis.creation s.benvStat.time.toNat).rootWritten = false := by
  have f := first_word (sto d s.currentTarget) 0 (s.benvStat.time.toNat % 2^64) 0 0 (by decide)
    (Nat.mod_lt _ (by decide)) (by decide)
    (by rw [slot_zero w]; unfold createdWord; simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero])
  exact ⟨f.1, f.2.1, f.2.2, rfl⟩

/-! The member in the model's terms. The hash functions are those the
contract computes (`abi.encode` of 32-byte words); the creation code computes
the plan, the head, the context and the stamp with exactly these words. -/

/-- `keccak256(abi.encode(WRITE, digest, epoch, writes, target, k))` in `_advance`. -/
def writeWord (digest epoch writes target : Nat) (k : Genesis.Key) : Nat :=
  Hk (be 32 writeTag ++ be 32 digest ++ be 32 epoch ++ be 32 writes ++ be 32 target ++
    be 32 k.profile ++ be 32 k.material ++ be 32 k.scope ++ be 32 k.start ++ be 32 k.height ++ be 32 k.rights)

/-- `keccak256(abi.encode(_domainOf(plan), target, h))`. -/
def contextOf (s : Sevm) (plan target : Nat) (h : Genesis.Head) : Nat :=
  Hk (be 32 (domainWord s plan) ++ be 32 target ++ be 32 h.digest ++ be 32 h.epoch ++ be 32 h.writes)

def hashes (s : Sevm) : Genesis.Hash where
  plan p := planWord p.era p.row p.profile p.material
  write := writeWord
  context := contextOf s
  stamp := bindHash
  date := dateHash
  bootstrap := factHash 0

/-- The key the member's code carries after the proxy. -/
abbrev keyOf (pk : Nat) : Nat := (Nat.toB256 pk).toNat

/-- The genesis of a member created with key `pk` at owner and chain `s`. -/
def member (s : Sevm) (pk : Nat) : Genesis.Member := ⟨hashes s, lsfId, keyOf pk⟩

private theorem be_key (pk : Nat) : be 32 (keyOf pk) = be 32 pk := by
  simp only [keyOf]
  rw [B256.toNat_toB256, Nat.lo_eq, show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num, be_mod]

/-- Era 1's plan hash: the Reset topic. -/
theorem member_plan : (member s pk).hash.plan (member s pk).plan = planWord 1 0 lsfId pk := by
  show planWord 1 0 lsfId (keyOf pk) = _
  unfold planWord
  rw [be_key]

/-- Group 0's head after the bootstrap write. -/
theorem member_head : (member s pk).head = ⟨headWord pk, 0, 1⟩ := by
  show (⟨writeWord 0 0 0 0 ⟨lsfId, keyOf pk, 0, 0, 0, 3⟩, 0, 0 + 1⟩ : Genesis.Head) = _
  unfold writeWord headWord writeBytes
  rw [be_key]

/-- Row 0's genesis stamp: both stamp topics of the bootstrap events. -/
theorem member_stamp : (member s pk).stamp = stampWord s pk := by
  unfold Genesis.Member.stamp
  rw [member_head, member_plan]
  rfl

/-- `Flat.Genesis.material` of the 77 bytes the constructor returns is its key. -/
theorem word_be (k x : Nat) : Genesis.word (be k x) = x % 256 ^ k := by
  induction k generalizing x with
  | zero => simp [be_zero, Genesis.word, Nat.mod_one]
  | succ k ih =>
    rw [be_succ]
    unfold Genesis.word at ih ⊢
    rw [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Nat.pow_succ', Nat.mod_mul]
    ring

theorem code_material (key : B256) :
    Genesis.material ((FlatProxy.runtime key).toList.map UInt8.toNat) = key.toNat := by
  have bytes : (FlatProxy.runtime key).toList.map UInt8.toNat =
      FlatProxy.proxy.data.toList.map UInt8.toNat ++ be 32 key.toNat := by
    rw [ByteArray.toList_eq_toList_data, FlatProxy.runtime_bytes, List.map_append, toBytes_eq, List.map_map]
    congr 1
    unfold be
    simp only [List.map_map, Function.comp_def, UInt8.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
  have plen : (FlatProxy.proxy.data.toList.map UInt8.toNat).length = 45 := by decide +kernel
  have len : (FlatProxy.proxy.data.toList.map UInt8.toNat ++ be 32 key.toNat).length = 77 := by
    rw [List.length_append, plen, be_length]
  rw [bytes]
  simp only [Genesis.material, len, ↓reduceIte]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le (by rw [be_length]), word_be, show (256 : Nat) ^ 32 = 2 ^ 256 by norm_num,
    Nat.mod_eq_of_lt (B256.toNat_lt _)]

/-- At creation the member's computed genesis, for the key in its code and
the block time, is what the previous constructor stored: era 1's plan, group
0's head, row 0 and its dated root, with the genesis profile admitted. The
words are those the creation code hashed and emitted. -/
theorem genesis_state (started : s.benvStat.time.toNat % 2^64 ≠ 0) :
    let m := member s pk
    let now := s.benvStat.time.toNat % 2^64
    m.hash.plan m.plan = planWord 1 0 lsfId pk ∧ m.head = ⟨headWord pk, 0, 1⟩ ∧ m.stamp = stampWord s pk ∧
    Genesis.era (Genesis.creation now) = 1 ∧ Genesis.planHash m (Genesis.creation now) = m.hash.plan m.plan ∧
    Genesis.head m (Genesis.creation now) 0 = m.head ∧ Genesis.rowAt m (Genesis.creation now) 0 = some m.row ∧
    Genesis.historyRoot m (Genesis.creation now) 0 = m.hash.date 0 m.stamp now ∧
    Genesis.admitted m (Genesis.creation now) m.profile = true ∧
    Genesis.planHash m (Genesis.creation now) = (Genesis.storedCreation m now).planHash ∧
    (∀ g, Genesis.head m (Genesis.creation now) g = Genesis.storedHead (Genesis.storedCreation m now) g) ∧
    (∀ row, Genesis.rowAt m (Genesis.creation now) row = Genesis.storedRow (Genesis.storedCreation m now) row) ∧
    (∀ row, Genesis.historyRoot m (Genesis.creation now) row = (Genesis.storedCreation m now).dated row) :=
  ⟨member_plan, member_head, member_stamp,
    Genesis.genesis (Nat.pos_of_ne_zero started) (Nat.mod_lt _ (by decide))⟩

/-! The represented initial book. -/

/-- The codec of a member created with key `pk`: the contract's slot and
plan hashes, a group-head commitment `head` chosen by the runtime proofs, and
row 0's genesis stamp. -/
def codec (s : Sevm) (pk : Nat) (head : Nat → Local.Group → Nat) : Codec :=
  ⟨_root_.Blanc.Lift.FlatSafeOwner.mapSlot, fun a => planWord a.height (rowId ⟨a.group, a.id⟩) a.verifier a.pk, head,
    fun _ _ _ => stampWord s pk, chainOf s, keyOf pk, stampWord s pk⟩

/-- The words a query reads besides slot 0 are not slot 0 (era 1). -/
structure Away (r : Agile.Row) (q : Scheme) : Prop where
  digest : (_root_.Blanc.Lift.FlatSafeOwner.mapSlot r.group (_root_.Blanc.Lift.FlatSafeOwner.mapSlot 1 groups.slot) + 0) % 2^256 ≠ 0
  head : (_root_.Blanc.Lift.FlatSafeOwner.mapSlot r.group (_root_.Blanc.Lift.FlatSafeOwner.mapSlot 1 groups.slot) + 1) % 2^256 ≠ 0
  row : (_root_.Blanc.Lift.FlatSafeOwner.mapSlot (rowId r) rows.slot + 3) % 2^256 ≠ 0
  status : (_root_.Blanc.Lift.FlatSafeOwner.mapSlot (Agile.ident q) status.slot + 0) % 2^256 ≠ 0

theorem bootstrap_reads {head : Nat → Local.Group → Nat} {r : Agile.Row} {q : Scheme}
    (w : Written s d) (started : s.benvStat.time.toNat % 2^64 ≠ 0)
    (blank : head r.group ⟨0, []⟩ = 0) (away : Away r q) :
    BootstrapReads (codec s pk head) (sto d s.currentTarget) r q := by
  obtain ⟨e, _, _, _⟩ := first_fields w
  have one : eraOf (sto d s.currentTarget) = 1 := by
    simp only [eraOf, e, Genesis.creation, Genesis.empty, ↓reduceIte]
  have zero : ∀ j, j % 2^256 ≠ 0 → sto d s.currentTarget j = 0 := fun j h => by rw [w j, if_neg h]
  refine ⟨⟨s.benvStat.time.toNat % 2^64, Nat.pos_of_ne_zero started, Nat.mod_lt _ (by decide), slot_zero w⟩,
    blank, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [groupWords, atSlot, one, codec]
    rw [zero _ (by rw [Nat.mod_mod]; exact away.digest)]
  · simp only [groupWords, atSlot, one, codec]
    exact zero _ (by rw [Nat.mod_mod]; exact away.head)
  · simp only [rowWords, atSlot, codec]
    exact zero _ (by rw [Nat.mod_mod]; exact away.row)
  · simp only [statusWords, atSlot, codec]
    exact zero _ (by rw [Nat.mod_mod]; exact away.status)

/-- Every query apart from slot 0 reads the initial book of era 1's plan with
the key in the member's code. -/
theorem bootstrap {head : Nat → Local.Group → Nat} {reads : Agile.Row → Scheme → Prop}
    (w : Written s d) (started : s.benvStat.time.toNat % 2^64 ≠ 0)
    (blank : ∀ g, head g ⟨0, []⟩ = 0) (away : ∀ r q, reads r q → Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId) :
    Rep (codec s pk head) reads (sto d s.currentTarget) (Agile.initial (firstPlan genesisId (keyOf pk))) :=
  Flat.Storage.bootstrap (fun r q h => bootstrap_reads w started (blank r.group) (away r q h)) named

end Blanc.Lift.Init.Member
