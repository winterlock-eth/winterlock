import FlatV.EditCredential

/-! The edit's signatures in model terms: the digest the bytecode signs is the model's digest of
the request with the grant's deadline, and each verifier answer, read through the profile
environment and the verifier interpretation, is the deadline oracle's check. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d o x : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env} {k : Credential}
  {g : Local.Group} {r : Agile.Row} {u v : Scheme}

/-- `keccak256(abi.encode(target, head(target >> 64), next, deadline))` in the model. -/
def modelBody (s : Sevm) (c : Codec) (m : Agile.State) (x : Option Credential) (deadline : Nat) : Nat :=
  let old := m.ledger.current.base.book (target s).group
  Hk (be 32 (rowId (target s)) ++ be 32 (c.head (target s).group old) ++ be 32 old.epoch ++
    be 32 old.writes.length ++ keyBytes x ++ be 32 deadline)

/-- `editDigest` in the model: role 0 the grant (Edit), role 1 the possession proof (Possess). -/
def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group) (x : Option Credential)
    (role deadline : Nat) : Nat :=
  statementWord s (c.plan m.ledger.current.base.era) (role+1) (rowId (actor s)) (c.stamp m.ledger (actor s) g)
    (modelBody s c m x deadline)

/-- The issuer's row as `rowAt(signer)` read it: the model's credential and stamp. -/
theorem signer_view (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (hs : cdw s 4 < 2^128)
    (src : RepAt c (words s b) m (actor s) v) (row : Agile.row m (actor s) = some (k,g)) :
    (lookup s b 4).era ≠ 0 ∧ rowCredential c.chain (lookup s b 4) = k ∧
      (lookup s b 4).stamp = c.stamp m.ledger (actor s) g :=
  view_row hash genesis (rowId_actor s) rfl hs src row

/-- The target group's head as `_head` read it is the model's group under the history codec. -/
theorem target_head (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (ht : cdw s 36 < 2^128) (dst : RepAt c (words s b) m (target s) u) :
    headOf s b (cdw s 36) = ⟨c.head (target s).group (m.ledger.current.base.book (target s).group),
      (m.ledger.current.base.book (target s).group).epoch,
      (m.ledger.current.base.book (target s).group).writes.length⟩ := by
  have hv := headOf_view hash genesis.key head (cdw s 36)
  have grp : cdw s 36 / 2^64 % 2^64 = (target s).group := by
    simp only [target]
    omega
  rw [grp, dst.digest, dst.writes, headAt_epoch, dst.groupEpoch] at hv
  exact hv

/-- The digest the bytecode signs for either role is the model's digest of the new value. -/
theorem digest_law {x : Option Credential} (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (head : c.head = historyHead) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) (bytes : keyBytes x = editKeyBytes s) (role : Nat)
    {deadline : Nat} (dl : deadline < 2^64) :
    editHash s b role deadline = modelDigest s c m g x role deadline := by
  have pl : planWord s b % 2^256 = c.plan m.ledger.current.base.era := (planWord_view genesis).trans src.plan
  have st : (rowView s b (cdw s 4)).stamp % 2^256 = c.stamp m.ledger (actor s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b _)]
    exact (signer_view hash genesis hs src row).2.2
  unfold editHash modelDigest modelBody editBody
  rw [pl, st, target_head hash genesis head ht dst]
  simp only [rowId_actor, rowId_target, bytes, Nat.mod_eq_of_lt dl]

theorem present_signing (a : Deadline.Action) (yes : Agile.present e.votes v = true) :
    Agile.present (e.signing a) v = true := yes

/-- The profile environment of the issuer's row as `rowAt(signer)` read it at entry. -/
def GrantEnvironment (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env) : Prop :=
  ProfileEnvironmentAt e b (lookup s b 4).id (profileOf c (words s b) (lookup s b 4).id)

/-- Interpretation of the issuer's verifier (external): a proof it accepts for the issuer's key
material and the model's grant digest signs the model's edit statement with the grant's deadline. -/
def GrantSound (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (k : Credential) (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 (keyMaterial k.key))
    (Nat.toB256 (modelDigest s c m g (replacement s d) 0 (grantDeadline s))) (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed k.key (.edit (domain s) m.ledger.current.base.era (changeRequest s d m g)) (grantDeadline s)
      (sig.map UInt8.toNat) = true

/-- The grant check is the oracle's check of the issuer's key on the edit statement. -/
theorem granted (fork : CoveredFork s.benvStat.fork) (answer : Answer s b) (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (hs : cdw s 4 < 2^128)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (row : Agile.row m (actor s) = some (k,g))
    (kind : Agile.kind (scheme k.key) = false) (span : (grantPtr s).toNat + (grantLen s).toNat < 2^256)
    (digest : editHash s b 0 (grantDeadline s) = modelDigest s c m g (replacement s d) 0 (grantDeadline s))
    (env : GrantEnvironment s b c e.votes) (sound : GrantSound s b d c m e k g) :
    Agile.checkKey (e.signing (action s d m g)) m.catalog k.key
      (.edit (domain s) m.ledger.current.base.era (changeRequest s d m g)) ((grantBytes s).map UInt8.toNat) = true := by
  obtain ⟨row', mem, _, y, _, same, at_, ⟨v⟩⟩ := answer
  obtain ⟨_, view, _⟩ := signer_view hash genesis hs src row
  have idv : (lookup s b 4).id = Agile.ident (scheme k.key) := by
    rw [← view, rowCredential_ident]
  have hid : keyId mem y = Agile.ident (scheme k.key) := by
    unfold keyId
    have lt : (lookup s b 4).id < 2^256 := rowView_id_lt s b _
    rw [at_.id, toNat_toB256', Nat.mod_eq_of_lt lt]
    exact idv
  have height0 : (lookup s b 4).height = 0 := by
    have h := rowCredential_kind c.chain (lookup s b 4)
    rw [view, kind] at h
    simpa using h.symm
  have hmat : mword mem (y+32) = Nat.toB256 (keyMaterial k.key) := by
    rw [at_.material, ← view, rowCredential_material]
  have hh : mword mem (y+128) = Nat.toB256 0 := by
    rw [at_.height]
    exact congrArg Nat.toB256 height0
  have acc := (v.accepts fork (by decide) (by rw [hh, toNat_toB256']; decide) span).state (v.state.trans same)
  have prof : profileWord (sto row' s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
    rw [sto_state same, profileWord_eq hash]
    rfl
  rw [hid, hmat, hh, prof, digest] at acc
  have signed := sound (grantBytes s) acc
  have enabled : m.catalog (scheme k.key) = .enabled := by
    rw [← src.catalog]
    have gate := (Gate.state same _).mp v.gate
    rw [hid] at gate
    exact gate_phase hash gate
  have obs : ObservedMatches b (Agile.ident (scheme k.key)) (keyProfile s b c k) := by
    have ob := (v.observed_at fork).transport same
    rw [hid] at ob
    rw [← prof]
    exact ob
  unfold GrantEnvironment at env
  rw [idv] at env
  have present := profile_law_at env (profileOf_lt c b s.currentTarget _) obs (scheme k.key) rfl
    (src.kindOf enabled)
  simp only [Agile.checkKey, Agile.active, enabled, decide_true, Bool.true_and,
    present_signing (action s d m g) present]
  simp only [Deadline.Env.signing, Deadline.managed, Deadline.deadlineOf, action, ↓reduceIte]
  exact signed

/-- The profile environment of the submitted profile at a state `o` where it was checked. -/
def NewEnvironment (s : Sevm) (o : Devm) (c : Codec) (e : Agile.Env) : Prop :=
  ProfileEnvironmentAt e o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0))

/-- Interpretation of the new key's verifier (external), at the state `o` the possession check ran
on: a proof it accepts for the submitted material and the model's possession digest signs the
model's possession statement with the grant's deadline. -/
def PossessionSound (s : Sevm) (o d : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0))
    (Nat.toB256 (keyWord s 68 32)) (Nat.toB256 (modelDigest s c m g (replacement s d) 1 (grantDeadline s)))
    (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed (installed s d).key (.possession (domain s) m.ledger.current.base.era (changeRequest s d m g))
      (grantDeadline s) (sig.map UInt8.toNat) = true

/-- The member's code is nonempty: its 77 bytes carry the genesis key. -/
theorem genesis_code (genesis : GenesisOf s b c) : (selfCode s b).toList ≠ [] := by
  have ne : genesisMaterial s b ≠ 0 := by
    rw [genesis.key]
    exact genesis.nonzero
  have size : (selfCode s b).size % 2^256 = 77 := by
    by_cases h : (selfCode s b).size % 2^256 = 77
    · exact h
    · exact absurd (by unfold genesisMaterial; rw [ite_eq_right h]) ne
  intro h
  have len := ByteArray.size_eq_length_toList (selfCode s b)
  rw [h, List.length_nil] at len
  rw [len] at size
  exact absurd size (by decide)

/-- The submitted profile is active in the model where it was checked (`_valid`'s `active`, or the
possession check's gate and observation), given its environment there. -/
theorem new_active {id : Nat} (hash : c.slot = mapSlot)
    (alike : Alike o b) (gate : Gate s o id) (obs : ObservedMatches o id (profileOf c (words s o) id))
    (named : Agile.ident v = id) (rep : RepAt c (words s b) m r v)
    (env : ProfileEnvironmentAt e.votes o id (profileOf c (words s o) id)) (a : Deadline.Action) :
    Agile.active (e.signing a) m.catalog v = true := by
  have ws : words s o = words s b := alike.sto
  have enabled : m.catalog v = .enabled := by
    rw [← rep.catalog, named]
    exact gate_phase hash ((Gate.storage alike.stor _).mp gate)
  have kind : (profileOf c (words s o) id).oneTime = Agile.kind v := by
    rw [ws, ← named]
    exact rep.kindOf enabled
  have present := profile_law_at env (profileOf_lt c o s.currentTarget _) obs v named.symm kind
  simp only [Agile.active, enabled, decide_true, Bool.true_and, present_signing a present]

/-- The possession check, at the state `o` it ran on, is the oracle's check of the new key on the
possession statement. -/
theorem possessed {mem : Mem} {K : Nat} (fork : CoveredFork s.benvStat.fork) (hash : c.slot = mapSlot)
    (genesis : GenesisOf s b c) (alike : Alike o b) (key : KeyAt s mem K 68)
    (v : VerifyAt s o mem K (editHash s o 1 (grantDeadline s)) 0 (slicePtr s 292) (sliceLen s 292))
    (span : (slicePtr s 292).toNat + (sliceLen s 292).toNat < 2^256)
    (digest : editHash s b 1 (grantDeadline s) = modelDigest s c m g (replacement s d) 1 (grantDeadline s))
    (named : Agile.ident (scheme (installed s d).key) = keyWord s 68 0) (reusable : keyWord s 68 128 = 0)
    (rep : RepAt c (words s b) m r (scheme (installed s d).key))
    (env : NewEnvironment s o c e.votes) (sound : PossessionSound s o d c m e g) :
    Agile.checkKey (e.signing (action s d m g)) m.catalog (installed s d).key
      (.possession (domain s) m.ledger.current.base.era (changeRequest s d m g)) (bytesAt s 292) = true := by
  have hid : keyId mem K = keyWord s 68 0 := by
    unfold keyId
    have lt : keyWord s 68 0 < 2^256 := cdw_lt s _
    rw [key.id, toNat_toB256', Nat.mod_eq_of_lt lt]
  have hh : mword mem (K+128) = Nat.toB256 0 := by
    rw [key.depth, reusable]
  have acc := (v.accepts fork (by decide) (by rw [hh, toNat_toB256']; decide) span).state v.state
  have prof : profileWord (sto o s.currentTarget) (keyWord s 68 0) = profileOf c (words s o) (keyWord s 68 0) :=
    profileWord_eq hash _ _ _
  rw [hid, key.material, hh, prof, Alike.editHash_eq alike (genesis_code genesis), digest] at acc
  have signed := sound (possessionBytes s) acc
  have obs := v.observed_at fork
  rw [hid, prof] at obs
  have gate := v.gate
  rw [hid] at gate
  have active := new_active hash alike gate obs named rep env (action s d m g)
  simp only [Agile.checkKey, active, Bool.true_and]
  simp only [Deadline.Env.signing, Deadline.managed, Deadline.deadlineOf, action, ↓reduceIte]
  exact signed

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.digest_law
#print axioms Blanc.Lift.FlatSafeOwner.Edit.granted
#print axioms Blanc.Lift.FlatSafeOwner.Edit.possessed
