import FlatV.Retire
import FlatV.DigestProof
import FlatV.VerifierPayload
import Flat.Agile.Deadline

/-! The verifier call of a successful retirement as a proof witness: the state
and memory at `_verify`, the issuer's key in that memory and what `_verify`
established for the digest at index zero. This introduces no on-chain receipt,
event or extra call. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}

/-- `row` is the state `_verify` starts from (equal to the pre-state), `memory`
its memory, `ptr` the issuer's key: the six words at `ptr` are the profile ID,
material, scope, start, height and rights of `rowAt(signer)`. -/
structure Invocation (s : Sevm) (b : Devm) where
  row : Devm
  memory : Mem
  ptr : Nat
  same : row.state = b.state
  key : ∃ x f, RowAt memory 128 f x ptr (rowView s b (cdw s 4))
  verified : Verified s row memory ptr (retireDigestWord s b (cdw s 4) (cdw s 36) (deadlineOf s)) 0

theorem invocation (h : Checks s b d) : Nonempty (Invocation s b) := by
  obtain ⟨row,memory,ptr,same,key,verified⟩ := h.proof
  exact ⟨⟨row,memory,ptr,same,key,verified⟩⟩

/-- Canonical verify(address,bytes32,bytes32,bytes32,uint64,uint8,bytes).
Management uses a reusable key, index zero and height zero. -/
def adapterInput (p : Profile) (material digest : Nat) (sig : Bytes) :=
  toU8 (be 4 0x4cb63b89 ++ be 32 p.dependency ++ be 32 p.parameters ++ be 32 material ++
    be 32 digest ++ be 32 0 ++ be 32 0 ++ be 32 224 ++ be 32 sig.length) ++ sig ++
    List.replicate ((32 - sig.length % 32) % 32) (0 : UInt8)

/-- The stored profile of a credential's verifier ID. -/
def keyProfile (s : Sevm) (b : Devm) (c : Codec) (k : Credential) :=
  profileOf c (words s b) (Agile.ident (scheme k.key))

/-- The key `_verify` read is the issuer's credential: its verifier ID, its
material and, for a reusable key, height zero. -/
theorem invocation_key {k : Credential} {g : Local.Group} (call : Retired s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    keyId x.memory x.ptr = Agile.ident (scheme k.key) ∧
      mword x.memory (x.ptr+32) = Nat.toB256 (keyMaterial k.key) ∧
      mword x.memory (x.ptr+128) = Nat.toB256 0 := by
  obtain ⟨_,_,at_⟩ := x.key
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl call.signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  obtain ⟨cid,_,_,cmat,cheight⟩ := corr
  refine ⟨?_,by rw [at_.material,cmat],by rw [at_.height,cheight kind]⟩
  unfold keyId
  rw [at_.id,toNat_toB256',Nat.mod_eq_of_lt (rowView_id_lt s b _),cid]

/-- The profile `_verify` used for that ID is the credential's stored profile. -/
theorem invocation_profile {k : Credential} (hash : c.slot = mapSlot) (x : Invocation s b) :
    profileWord (sto x.row s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
  rw [sto_state x.same, profileWord_eq hash]
  rfl

/-- What the verifier accepted, in model terms: the issuer's profile accepted the
decoded proof for the issuer's key material and the model's retirement digest with
the signed deadline, at index and height zero. -/
theorem verifier_payload {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false)
    (span : (proofPtr s).toNat + (proofLen s).toNat < 2^256) :
    Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 (keyMaterial k.key))
      (Nat.toB256 (modelHash s c m g (deadlineOf s))) (Nat.toB256 0) (Nat.toB256 0) (proofBytes s) := by
  obtain ⟨v⟩ := x.verified
  obtain ⟨hid,hmat,hh⟩ := invocation_key call hash genesis x rep row kind
  have acc := (v.accepts fork (by decide) (by rw [hh,toNat_toB256']; decide) span).state
    (v.state.trans x.same)
  rw [hid,hmat,hh,invocation_profile hash x,
    digest_law hash genesis call.signer rep target row (deadlineOf s)] at acc
  exact acc

/-- Interpretation of the issuer's verifier (external): a signature that the
verifier of the credential's profile accepts for its key material and the model's
retirement digest signs the model's retirement statement with that deadline. -/
def VerifierSound (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (k : Credential) (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k)
    (Nat.toB256 (keyMaterial k.key)) (Nat.toB256 (modelHash s c m g (deadlineOf s)))
    (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) (deadlineOf s)
      (sig.map UInt8.toNat) = true

theorem verifier_of_answer {k : Credential} {g : Local.Group} {e : Deadline.Env}
    (fork : CoveredFork s.benvStat.fork) (call : Retired s b d)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (target : TargetEpoch c s b m) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false)
    (span : (proofPtr s).toNat + (proofLen s).toNat < 2^256) (sound : VerifierSound s b c m e k g) :
    e.signed k.key (.edit (domain s) m.ledger.current.base.era (request s m g)) (deadlineOf s)
      ((proofBytes s).map UInt8.toNat) = true :=
  sound _ (verifier_payload fork call hash genesis x rep target row kind span)

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.invocation
#print axioms Blanc.Lift.FlatSafeOwner.invocation_key
#print axioms Blanc.Lift.FlatSafeOwner.invocation_profile
#print axioms Blanc.Lift.FlatSafeOwner.verifier_payload
#print axioms Blanc.Lift.FlatSafeOwner.verifier_of_answer
