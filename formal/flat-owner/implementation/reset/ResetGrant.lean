import FlatV.ResetSigner
import FlatV.ResetStep

/-! The two verifier answers of a successful reset as the deadline oracle's checks: the
issuer's verifier accepted the release digest and the successor's verifier the acceptance
digest, both digests being the model's for the consent and the signed deadline. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {reads : Agile.Row → Scheme → Prop} {k : Credential} {g : Local.Group}

/-- The acceptance's verifier call as a proof witness: the state it ran on (the entry's
storage, every nonempty code kept), the successor's root key in memory and what `_verify`
established. -/
structure Acceptance (s : Sevm) (b : Devm) where
  row : Devm
  memory : Mem
  ptr : Nat
  stor : row.getStor = b.getStor
  code : ∀ z, (b.getCode z).toList ≠ [] → row.getCode z = b.getCode z
  root : RootAt memory ptr s
  verified : VerifiedAt s row memory ptr (resetHash s row 1 (acceptDeadline s)) 0
    (ptrAt s (acceptPos s)) (lenAt s (acceptPos s))

theorem acceptance (auth : Authorized s b) : Nonempty (Acceptance s b) := by
  obtain ⟨row,memory,ptr,stor,code,_,root,verified⟩ := auth.acceptance
  exact ⟨⟨row,memory,ptr,stor,code,root,verified⟩⟩

/-- Interpretation of the issuer's verifier (external): a signature that the verifier of the
credential's profile accepts for its key material and the model's release digest signs the
model's release statement with the release deadline. -/
def ReleaseSound (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (k : Credential) (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k)
    (Nat.toB256 (keyMaterial k.key)) (Nat.toB256 (modelDigest s c m g 0 (releaseDeadline s)))
    (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed k.key (.reset .release (consent s m)) (releaseDeadline s) (sig.map UInt8.toNat) = true

/-- Interpretation of the successor's verifier (external), at the state `u` the acceptance
check ran on: a signature it accepts for the plan's material and the model's acceptance
digest signs the model's acceptance statement with the acceptance deadline. -/
def AcceptSound (s : Sevm) (u : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (g : Local.Group) : Prop :=
  ∀ sig : Bytes, Accepts s u (cdw s 100) (profileOf c (words s u) (cdw s 100))
    (Nat.toB256 (cdw s 132)) (Nat.toB256 (modelDigest s c m g 1 (acceptDeadline s)))
    (Nat.toB256 0) (Nat.toB256 0) sig →
    e.signed (plan s).key (.reset .accept (consent s m)) (acceptDeadline s) (sig.map UInt8.toNat) = true

/-- The profile environment of the issuer's row as `rowAt` read it. -/
def ReleaseEnvironment (s : Sevm) (b : Devm) (c : Codec) (e : Agile.Env) : Prop :=
  ProfileEnvironmentAt e b (rowView s b (cdw s 4)).id (profileOf c (words s b) (rowView s b (cdw s 4)).id)

/-- The profile environment of the successor's profile at the acceptance check's state. -/
def AcceptEnvironment (s : Sevm) (u : Devm) (c : Codec) (e : Agile.Env) : Prop :=
  ProfileEnvironmentAt e u (cdw s 100) (profileOf c (words s u) (cdw s 100))

theorem signing_present (v : Scheme) (yes : Agile.present e.votes v = true) :
    Agile.present (oracle e s m) v = true := yes

/-- What the release verifier accepted, in model terms: the issuer's profile accepted the
release proof for the issuer's key material and the model's release digest. -/
theorem release_payload (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b)
    (hash : c.slot = mapSlot) (sign : Signer s b c m k g) (data : s.data.length < 2^256)
    {row : Devm} {mem : Mem} {f f1 x y : Nat} (same : row.state = b.state)
    (at_ : RowAt mem f f1 x y (rowView s b (cdw s 4)))
    (v : VerifyAt s row mem y (resetHash s b 0 (releaseDeadline s)) 0 (ptrAt s (releasePos s))
      (lenAt s (releasePos s))) :
    keyId mem y = Agile.ident (scheme k.key) ∧
      Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 (keyMaterial k.key))
        (Nat.toB256 (modelDigest s c m g 0 (releaseDeadline s))) (Nat.toB256 0) (Nat.toB256 0) (releaseBytes s) := by
  have hid : keyId mem y = Agile.ident (scheme k.key) := by
    unfold keyId
    rw [at_.id, toNat_toB256', Nat.mod_eq_of_lt (rowView_id_lt s b _), sign.profile]
  have hmat : mword mem (y+32) = Nat.toB256 (keyMaterial k.key) := by rw [at_.material, sign.material]
  have hh : mword mem (y+128) = Nat.toB256 0 := by rw [at_.height, sign.height]
  have acc := (v.accepts fork (by decide) (by rw [hh, toNat_toB256']; decide) (auth.releaseSpan data)).state
    (v.state.trans same)
  have prof : profileWord (sto row s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
    rw [sto_state same, profileWord_eq hash]
    rfl
  rw [hid, hmat, hh, prof, sign.digest] at acc
  exact ⟨hid, acc⟩

/-- The release check is the oracle's check of the issuer's key on the release statement. -/
theorem released (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b)
    (hash : c.slot = mapSlot) (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (sign : Signer s b c m k g) (data : s.data.length < 2^256)
    (env : ReleaseEnvironment s b c e.votes) (sound : ReleaseSound s b c m e k g) :
    Agile.checkKey (oracle e s m) m.catalog k.key (.reset .release (consent s m))
      ((releaseBytes s).map UInt8.toNat) = true := by
  obtain ⟨row,mem,f,f1,x,y,same,_,at_,⟨v⟩⟩ := auth.release
  obtain ⟨hid,acc⟩ := release_payload fork auth hash sign data same at_ v
  have prof : profileWord (sto row s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
    rw [sto_state same, profileWord_eq hash]
    rfl
  have signed := sound (releaseBytes s) acc
  have enabled : m.catalog (scheme k.key) = .enabled := by
    rw [← rep.catalog]
    have gate := (Gate.state same _).mp v.gate
    rw [hid] at gate
    exact gate_phase hash gate
  have obs : ObservedMatches b (Agile.ident (scheme k.key)) (keyProfile s b c k) := by
    have o := (v.observed_at fork).transport same
    rw [hid] at o
    rw [← prof]
    exact o
  unfold ReleaseEnvironment at env
  rw [sign.profile] at env
  have present := profile_law_at env (profileOf_lt c b s.currentTarget _) obs (scheme k.key) rfl
    (rep.kindOf enabled)
  simp only [Agile.checkKey, Agile.active, enabled, decide_true, Bool.true_and, signing_present _ present]
  simp only [oracle, Deadline.Env.signing, Deadline.managed, Deadline.deadlineOf, action, ↓reduceIte]
  exact signed

/-- What the acceptance verifier accepted, in model terms, at the state it ran on: the
successor's profile accepted the acceptance proof for the plan's material and the model's
acceptance digest. -/
theorem accept_payload (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (x : Acceptance s b)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (sign : Signer s b c m k g)
    (data : s.data.length < 2^256)
    (v : VerifyAt s x.row x.memory x.ptr (resetHash s x.row 1 (acceptDeadline s)) 0
      (ptrAt s (acceptPos s)) (lenAt s (acceptPos s))) :
    keyId x.memory x.ptr = cdw s 100 ∧
      Accepts s x.row (cdw s 100) (profileOf c (words s x.row) (cdw s 100)) (Nat.toB256 (cdw s 132))
        (Nat.toB256 (modelDigest s c m g 1 (acceptDeadline s))) (Nat.toB256 0) (Nat.toB256 0) (acceptBytes s) := by
  have st : sto x.row s.currentTarget = sto b s.currentTarget := funext (sto_of_stor (congrFun x.stor) _)
  have gm : genesisMaterial s x.row = genesisMaterial s b := ((genesis.keep x.code).key).trans genesis.key.symm
  have hid : keyId x.memory x.ptr = cdw s 100 := by
    unfold keyId
    rw [x.root.id, toNat_toB256', Nat.mod_eq_of_lt (cdw_lt s 100)]
  have acc := (v.accepts fork (by decide) (by rw [x.root.height, toNat_toB256']; decide)
    (auth.acceptSpan data)).state v.state
  have prof : profileWord (sto x.row s.currentTarget) (cdw s 100) = profileOf c (words s x.row) (cdw s 100) :=
    profileWord_eq hash _ _ _
  rw [hid, x.root.material, x.root.height, prof, resetHash_eq st gm, sign.digest] at acc
  exact ⟨hid, acc⟩

/-- The acceptance check is the oracle's check of the plan's key on the acceptance statement. -/
theorem accepted (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (x : Acceptance s b)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (rep : RepAt c (words s b) m (actor s) (scheme (plan s).key))
    (sign : Signer s b c m k g) (data : s.data.length < 2^256)
    (env : AcceptEnvironment s x.row c e.votes) (sound : AcceptSound s x.row c m e g) :
    Agile.checkKey (oracle e s m) m.catalog (plan s).key (.reset .accept (consent s m))
      ((acceptBytes s).map UInt8.toNat) = true := by
  obtain ⟨v⟩ := x.verified
  obtain ⟨hid,acc⟩ := accept_payload fork auth x hash genesis sign data v
  have ws : words s x.row = words s b := funext (sto_of_stor (congrFun x.stor) _)
  have prof : profileWord (sto x.row s.currentTarget) (cdw s 100) = profileOf c (words s x.row) (cdw s 100) :=
    profileWord_eq hash _ _ _
  have signed := sound (acceptBytes s) acc
  have enabled : m.catalog (scheme (plan s).key) = .enabled := by
    rw [← rep.catalog]
    have gate := (Gate.storage x.stor _).mp v.gate
    rw [hid] at gate
    exact gate_phase hash gate
  have obs : ObservedMatches x.row (cdw s 100) (profileOf c (words s x.row) (cdw s 100)) := by
    have o := v.observed_at fork
    rw [hid, prof] at o
    exact o
  have kind : (profileOf c (words s x.row) (cdw s 100)).oneTime = Agile.kind (scheme (plan s).key) := by
    rw [ws]
    exact rep.kindOf enabled
  have present := profile_law_at env (profileOf_lt c x.row s.currentTarget _) obs (scheme (plan s).key) rfl kind
  simp only [Agile.checkKey, Agile.active, enabled, decide_true, Bool.true_and, signing_present _ present]
  simp only [oracle, Deadline.Env.signing, Deadline.managed, Deadline.deadlineOf, action, ↓reduceIte]
  exact signed

/-- The issuer's row and both verifier answers give the deadline model's reset step at the
block's time, and the successor manages the new book. -/
theorem grant (fork : CoveredFork s.benvStat.fork) (auth : Authorized s b) (x : Acceptance s b)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (gh : GenesisHead c)
    (pre : Rep c reads (words s b) m)
    (source : ∀ k g, Agile.row m (actor s) = some (k,g) → reads (actor s) (scheme k.key))
    (target : reads (actor s) (scheme (plan s).key))
    (history : ∃ p, Agile.Run (domain s) (Agile.initial p) m) (data : s.data.length < 2^256)
    (envRelease : ReleaseEnvironment s b c e.votes) (envAccept : AcceptEnvironment s x.row c e.votes)
    (sound : ∀ k g, Agile.row m (actor s) = some (k,g) → Agile.kind (scheme k.key) = false →
      ReleaseSound s b c m e k g ∧ AcceptSound s x.row c m e g) :
    ∃ k g, Agile.row m (actor s) = some (k,g) ∧ Signer s b c m k g ∧
      Deadline.step e (domain s) s.benvStat.time.toNat m (action s m) (heir s) = some (next s m) ∧
      Agile.manager (oracle e s m) (next s m) (heir s) = true := by
  obtain ⟨k,g,found,sign⟩ := signer hash genesis gh (pre _ _ target) history auth
  obtain ⟨rel,acc⟩ := sound k g found sign.reusable
  have r := released fork auth hash (pre _ _ (source k g found)) sign data envRelease rel
  have a := accepted fork auth x hash genesis (pre _ _ target) sign data envAccept acc
  exact ⟨k,g,found,sign,step found sign.release sign.advance sign.distinct r a auth.releaseOpen
    auth.acceptOpen⟩

end Blanc.Lift.FlatSafeOwner.Reset
