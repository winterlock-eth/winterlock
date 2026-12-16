import FlatV.ConfigProof
import FlatV.RetireBridge

/-! The configure call in the deadline model: the order it carries, the state it
leads to, and what the verifier call establishes about the model's digest. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}

/-- The row the call names as the manager left after it (calldata word 292). -/
def survivor (s : Sevm) : Agile.Row := ⟨cdw s 292 / 2^64,cdw s 292 % 2^64⟩

theorem rowId_survivor (s : Sevm) : rowId (survivor s) = cdw s 292 := by
  simp only [rowId,survivor]
  omega

def target (s : Sevm) : Scheme :=
  if (proposed s).oneTime then .oneTime (targetId s) else .reusable (targetId s)

theorem ident_target (s : Sevm) : Agile.ident (target s) = targetId s := by
  unfold target
  split <;> rfl

theorem kind_target (s : Sevm) : Agile.kind (target s) = (proposed s).oneTime := by
  unfold target
  cases (proposed s).oneTime <;> rfl

def switch (s : Sevm) : Agile.Switch := if cdw s 228 = 0 then .retire else .enable

def order (s : Sevm) (m : Agile.State) (g : Local.Group) : Agile.Order :=
  ⟨m.ledger.current.base.era,actor s,g,target s,switch s⟩

/-- The catalog after the call; the ledger is unchanged. -/
def next (s : Sevm) (m : Agile.State) (g : Local.Group) : Agile.State :=
  ⟨m.ledger,Agile.toggle m.catalog (order s m g)⟩

/-- The model's configure call: the order, the signed deadline and the decoded proof. -/
def action (s : Sevm) (m : Agile.State) (g : Local.Group) : Deadline.Action :=
  .configure (order s m g) ⟨configDeadline s,(configProof s).map UInt8.toNat⟩

/-- `configureDigest(signer, id, enable, deadline)` of the model's order. -/
def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) : Nat :=
  let r := order s m g
  statementWord s (c.plan r.era) 0 (rowId r.signer) (c.stamp m.ledger r.signer r.stamp)
    (configBody (Agile.ident r.target) (if r.action == .enable then 1 else 0) (configDeadline s))

private theorem actionWord (flag : cdw s 228 < 2) :
    (if switch s == .enable then 1 else 0) = cdw s 228 := by
  rcases (show cdw s 228 = 0 ∨ cdw s 228 = 1 by omega) with zero | one
  · rw [switch,zero]; rfl
  · rw [switch,one]; rfl

/-- The digest the bytecode signs is the model's digest of the order. -/
theorem digest_law {k : Credential} {g : Local.Group} (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (signer : cdw s 4 < 2^128) (flag : cdw s 228 < 2)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) :
    configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s) = modelDigest s c m g := by
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  have plan : planWord s b % 2^256 = c.plan m.ledger.current.base.era := by
    rw [← rep.plan]
    unfold planWord planOf
    by_cases z : sto b s.currentTarget 0 % 2^64 = 0
    · have z' : era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_left z, ite_eq_left z', genesis.key, Nat.mod_eq_of_lt (by unfold genesisPlanOf; exact Hk_lt _)]
      exact genesis.plan.symm
    · have z' : ¬ era.read (words s b) = 0 := by
        simp only [era, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
        exact z
      rw [ite_eq_right z, ite_eq_right z']
      simp only [planHash, Field.read, words, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  have stamp : (rowView s b (cdw s 4)).stamp % 2^256 = c.stamp m.ledger (actor s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b _)]
    exact corr.2.2.1
  unfold configDigestWord modelDigest order
  dsimp only
  rw [plan, stamp, rowId_actor, ident_target, actionWord flag]

/-- The verifier call of a successful configure as a proof witness, as for
retirement (`Invocation`): the state and memory at `_verify`, the issuer's key in
that memory and what `_verify` established for the configure digest. -/
structure Invocation (s : Sevm) (b : Devm) where
  row : Devm
  memory : Mem
  ptr : Nat
  same : row.state = b.state
  key : ∃ x f, RowAt memory 128 f x ptr (rowView s b (cdw s 4))
  verified : VerifiedAt s row memory ptr
    (configDigestWord s b (cdw s 4) (targetId s) (cdw s 228) (configDeadline s)) 0 (configPtr s) (configLen s)

theorem invocation (h : Authorized s b) : Nonempty (Invocation s b) := by
  obtain ⟨row,memory,ptr,same,key,verified⟩ := h.proof
  exact ⟨⟨row,memory,ptr,same,key,verified⟩⟩

theorem invocation_key {k : Credential} {g : Local.Group} (auth : Authorized s b)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    keyId x.memory x.ptr = Agile.ident (scheme k.key) ∧
      mword x.memory (x.ptr+32) = Nat.toB256 (keyMaterial k.key) ∧
      mword x.memory (x.ptr+128) = Nat.toB256 0 := by
  obtain ⟨_,_,at_⟩ := x.key
  have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl auth.signer
  dsimp only at corr
  simp only [rep.credential,row,Option.map_some] at corr
  obtain ⟨cid,_,_,cmat,cheight⟩ := corr
  refine ⟨?_,by rw [at_.material,cmat],by rw [at_.height,cheight kind]⟩
  unfold keyId
  rw [at_.id,toNat_toB256',Nat.mod_eq_of_lt (rowView_id_lt s b _),cid]

/-- What the verifier accepted, in model terms: the issuer's profile accepted the
decoded proof for the issuer's key material and the model's configure digest. -/
theorem verifier_payload {k : Credential} {g : Local.Group}
    (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (x : Invocation s b)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false)
    (span : (configPtr s).toNat + (configLen s).toNat < 2^256) :
    Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 (keyMaterial k.key))
      (Nat.toB256 (modelDigest s c m g)) (Nat.toB256 0) (Nat.toB256 0) (configProof s) := by
  obtain ⟨v⟩ := x.verified
  obtain ⟨hid,hmat,hh⟩ := invocation_key auth hash genesis x rep row kind
  have acc := (v.accepts fork (by decide) (by rw [hh,toNat_toB256']; decide) span).state
    (v.state.trans x.same)
  have prof : profileWord (sto x.row s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
    rw [sto_state x.same, profileWord_eq hash]
    rfl
  rw [hid,hmat,hh,prof,digest_law hash genesis auth.signer auth.flag rep row] at acc
  exact acc

end Blanc.Lift.FlatSafeOwner.Config
