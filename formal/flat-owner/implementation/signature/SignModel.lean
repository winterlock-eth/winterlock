import FlatV.SignProof
import FlatV.SignPrior
import FlatV.DigestProof

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b a : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {k : Credential} {g : Local.Group} {idx : Nat}

/-- The last three ABI words distinguish a message from a transaction
and bind both the signed nonce and the transaction lane. -/
def purposeBytes : Purpose → List Nat
  | .msg => be 32 1 ++ be 32 0 ++ be 32 0
  | .tx n lane => be 32 0 ++ be 32 n ++ be 32 lane.val

def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) :=
  let q := query s g
  let body := Hk (be 32 (rowId (signer s)) ++ be 32 q.account.safe ++ be 32 q.hash ++ purposeBytes q.purpose)
  statementWord s (c.plan m.ledger.current.base.era) 6 (rowId (signer s))
    (c.stamp m.ledger (signer s) g) body

theorem digest_eq (env : Envelope s b) (old : Prior s b c m k g) :
    modelDigest s c m g = signedDigest s b := by
  have hn : nonce s < 2^256 := cdw_lt ..
  have hk := env.kind
  have stamp := old.stamp
  unfold voter at stamp
  have stamp' : (rowView s b (row s)).stamp % 2^256 = c.stamp m.ledger (signer s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b (row s))]
    exact stamp
  simp only [modelDigest,signedDigest,approvalDigest,approvalWord,query,wallet,rowId_signer,old.plan,
    stamp',voteBytes,voteNonce,purpose]
  by_cases msg : kind s = 2
  · simp [msg,purposeBytes,toNat_toB256',List.append_assoc]
  have lt : kind s < 2 := by omega
  simp only [ite_eq_right msg,purposeBytes,toNat_toB256',Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt lt,List.append_assoc]

def statementFor (s : Sevm) (m : Agile.State) (g : Local.Group) (key : Key) (idx : Nat) :=
  let q := query s g
  let era := m.ledger.current.base.era
  match key with
  | .reusable .. => Agile.Statement.reusable (FlatSafeOwner.domain s) era (signer s).group g q.id q.gen q.account q.purpose q.hash
  | .wots .. => Agile.Statement.leaf (FlatSafeOwner.domain s) era (signer s).group g q.id q.gen q.account idx q.hash

/-- Every row ID `rowAt` returns fits a word. -/
theorem rowView_id_lt (s : Sevm) (b : Devm) (z : Nat) : (rowView s b z).id < 2^256 := by
  unfold rowView rawRow
  dsimp only
  split <;> (try split) <;> (try split) <;> simp only [blank, genesisData, loadData]
  all_goals first
    | decide
    | (split
       · exact sto_lt ..
       · unfold builtinId; repeat' split
         all_goals decide)

/-- With the member's genesis key known (`GenesisOf`), the state a vote read its row on (same
storage, code kept) gives the entry state's row and digest. -/
theorem voter_keep (genesis : GenesisOf s b c) (same : a.getStor = b.getStor) (kept : CodeKept b a) :
    voter s a = voter s b ∧ signedDigest s a = signedDigest s b := by
  have key : genesisMaterial s a = genesisMaterial s b := by
    rw [(genesis.keep kept).key, genesis.key]
  have row : ∀ z, rowView s a z = rowView s b z := fun _ => rowView_keep same key
  refine ⟨row _,?_⟩
  unfold signedDigest approvalDigest approvalWord
  rw [planWord_keep same key, row]

/-- Interpretation of the key's profile, restricted to one scheme and to states with the
entry's storage where the owner observed the profile (`_present`, or a built-in's code hash). -/
structure Interprets (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env) (v : Scheme) : Prop where
  registered : profileHash (profileOf c (words s b) (Agile.ident v)) = Agile.ident v
  digest : let p := profileDescriptor (profileOf c (words s b) (Agile.ident v))
           e.digest p = descriptorHash p
  observe : ∀ (u : Devm), u.getStor = b.getStor →
    ObservedMatches u (Agile.ident v) (profileOf c (words s b) (Agile.ident v)) →
    e.observe v = observeProfile u (Agile.ident v) (profileOf c (words s b) (Agile.ident v))

/-- `_verify` accepted the key `k` (its ID, material and height at `y`), a digest, an index and
the envelope's proof slice, on state `a`. -/
def VerifiedKey (s : Sevm) (a : Devm) (mem : Mem) (y : Nat) (k : Key) (digest idx : Nat) : Prop :=
  keyId mem y = Agile.ident (scheme k) ∧ mword mem (y+32) = Nat.toB256 (keyMaterial k) ∧
    mword mem (y+128) = Nat.toB256 (keyHeight k) ∧
    VerifiedAt s a mem y digest idx (Nat.toB256 (proofPtr s)) (Nat.toB256 (proofLen s))

/-- Only the interpretation of a positive `_verify` for this exact approval, key and proof is
required from the verifier. -/
def SoundFor (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (k : Credential) (g : Local.Group) (idx : Nat) :=
  ∀ (a : Devm) (mem : Mem) (y : Nat), a.getStor = b.getStor → CodeKept b a →
    VerifiedKey s a mem y k.key (modelDigest s c m g) idx →
    e.verify k.key (statementFor s m g k.key idx) (query s g).sig = true

/-- A profile `_verify` accepted (admitted, not retired, observed) is active in the model. -/
theorem active_of_verify {v : Scheme} {mem : Mem} {y digest i : Nat} {ptr len : B256}
    (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (rep : RepAt c (words s b) m (signer s) v) (profile : Interprets s b c e v)
    (same : a.getStor = b.getStor) (x : VerifyAt s a mem y digest i ptr len)
    (id : keyId mem y = Agile.ident v) :
    Agile.active e m.catalog v = true := by
  have stor : sto a s.currentTarget = sto b s.currentTarget :=
    funext (sto_of_stor (congrFun same) s.currentTarget)
  have gate := x.gate
  have obs := x.observed_at fork
  rw [id] at gate obs
  rw [profileWord_eq hash, stor] at obs
  have obs' : ObservedMatches a (Agile.ident v) (profileOf c (words s b) (Agile.ident v)) := obs
  have enabled : m.catalog v = .enabled := by
    rw [← rep.catalog]
    have := gate_phase (c := c) hash gate
    unfold words at this ⊢
    rw [stor] at this
    exact this
  have kind := rep.kindOf enabled
  have lt := profileOf_lt c b s.currentTarget (Agile.ident v)
  have present : Agile.present e v = true := by
    rw [Agile.present, profile.observe a same obs', observeProfile]
    simp only [obs', ↓reduceIte, Option.any_some, decide_eq_true_eq]
    exact ⟨kind, profile.digest.trans ((descriptor_hash lt).trans profile.registered)⟩
  simp [Agile.active, enabled, present]

theorem model_check (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (rep : RepAt c (words s b) m (signer s) (scheme k.key))
    (env : Envelope s b) (old : Prior s b c m k g) (answer : Accepted s b idx)
    (profile : Interprets s b c e (scheme k.key)) (sound : SoundFor s b c m e k g idx) :
    Agile.checkKey e m.catalog k.key (statementFor s m g k.key idx) (query s g).sig = true := by
  obtain ⟨a,mem,x,y,fe,same,kept,key,⟨ver⟩⟩ := answer
  obtain ⟨hrow,dig⟩ := voter_keep genesis same kept
  rw [hrow] at key
  rw [dig, ← digest_eq env old] at ver
  have id : keyId mem y = Agile.ident (scheme k.key) := by
    unfold keyId
    rw [key.id, toNat_toB256', voter, Nat.mod_eq_of_lt (rowView_id_lt s b (row s))]
    exact old.profile
  have material : mword mem (y+32) = Nat.toB256 (keyMaterial k.key) := by
    rw [key.material]
    exact congrArg Nat.toB256 old.material
  have height : mword mem (y+128) = Nat.toB256 (keyHeight k.key) := by
    rw [key.height]
    exact congrArg Nat.toB256 old.height
  refine Bool.and_eq_true_iff.mpr ⟨active_of_verify fork hash rep profile same ver id,
    sound a mem y same kept ⟨id,material,height,⟨ver⟩⟩⟩

end Blanc.Lift.FlatSafeOwner.Sign
