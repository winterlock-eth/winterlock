import FlatV.EditPrior
import FlatV.AdapterLsf

/-! leanSphincs-f for both edit proofs. Every member starts on built-in profile 1: then no code
premise is needed, as the contract compares the code hash at the pinned address (`lsf_code`). A
configured profile needs `LsfPins`. The `*_sound_lsf` results discharge the interpretation
obligations `GrantSound` and `PossessionSound` of `Context`. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}
  {v u : Scheme}

/-- The verifier of profile `id` is leanSphincs-f at state `a`: built-in profile 1 with the verified
runtime at its pinned address, or a configured profile `p` with `LsfPins`. -/
def LsfAt (s : Sevm) (a : Devm) (id : Nat) (p : Profile) : Prop :=
  (builtinCode id = 1 ∧ a.getCode lsfDependency = LeanSphincsFVerifier.code) ∨
    (builtinCode id = 0 ∧ LsfPins s a p)

theorem accepts_lsf_at {a : Devm} {id : Nat} {p : Profile} {key digest : Nat} {sig : Bytes}
    (fork : CoveredFork s.benvStat.fork) (route : LsfAt s a id p)
    (acc : Accepts s a id p (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) sig) :
    sig.length = 4660 ∧
    LeanSphincsF.verify LsfEvm.Hk (be 32 key) (be 32 digest) (sig.map UInt8.toNat) = true := by
  rcases acc with ⟨nz,acc⟩ | ⟨zero,bound,answer⟩ <;> rcases route with ⟨one,code⟩ | ⟨zero',pins⟩
  · rw [one] at acc
    exact builtin_lsf_verify fork code acc
  · exact absurd zero' nz
  · rw [one] at zero
    exact absurd zero (by decide)
  · exact configured_lsf_verify fork pins bound answer

/-- The submitted key material is the installed key's. -/
theorem installed_material (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d)) :
    keyMaterial (installed s d).key = keyWord s 68 32 := by
  rw [installed_eq image fresh fork sel nz sep run, rowCredential_material]
  rfl

/-- The grant of every edit, when the issuer's verifier is leanSphincs-f: the grant bytes verify
for the issuer's key material and the model's edit digest with the signed deadline. With built-in
profile 1 no code premise is needed: the code at the pinned address is the verified runtime, or a
different byte string with the same Keccak-256 hash. -/
theorem grant_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false)
    (bytes : keyBytes (replacement s d) = editKeyBytes s)
    (lsf : builtinCode (Agile.ident (scheme k.key)) = 1 ∨
      (builtinCode (Agile.ident (scheme k.key)) = 0 ∧ LsfPins s b (keyProfile s b c k))) :
    ((grantBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key))
        (be 32 (modelDigest s c m g (replacement s d) 0 (grantDeadline s)))
        ((grantBytes s).map UInt8.toNat) = true) ∨
      KeccakCollision (b.getCode lsfDependency) LeanSphincsFVerifier.code := by
  obtain ⟨hs, ht, _, _, _, gspan, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨_, _, dl, answer⟩ := edit_grant image fresh fork sel run
  have digest := digest_law hash genesis head hs ht src dst row bytes 0 dl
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
  have acc := (v.accepts fork (by decide) (by rw [hh, toNat_toB256']; decide) (gspan data)).state
    (v.state.trans same)
  have prof : profileWord (sto row' s.currentTarget) (Agile.ident (scheme k.key)) = keyProfile s b c k := by
    rw [sto_state same, profileWord_eq hash]
    rfl
  rw [hid, hmat, hh, prof, digest] at acc
  have code := getCode_of_state (v.state.trans same) lsfDependency
  rcases lsf with one | ⟨zero, pins⟩
  · rcases v.lsf_code (by rw [hid]; exact one) with good | clash
    · exact Or.inl (accepts_lsf_at fork (Or.inl ⟨one, code.symm.trans good⟩) acc)
    · rw [code] at clash
      exact Or.inr clash
  · exact Or.inl (accepts_lsf_at fork (Or.inr ⟨zero, pins⟩) acc)

/-- A new reusable key proves possession over its own digest. When its verifier is leanSphincs-f
at the state `o` the check ran on, the possession bytes verify for the submitted material and the
model's possession digest. -/
theorem possession_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (nz : keyWord s 68 0 ≠ 0) (reusable : keyWord s 68 128 = 0)
    (checked : Checked s b o)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) (bytes : keyBytes (replacement s d) = editKeyBytes s)
    (lsf : builtinCode (keyWord s 68 0) = 1 ∨
      (builtinCode (keyWord s 68 0) = 0 ∧ LsfPins s o (profileOf c (words s o) (keyWord s 68 0)))) :
    ((possessionBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyWord s 68 32))
        (be 32 (modelDigest s c m g (replacement s d) 1 (grantDeadline s)))
        ((possessionBytes s).map UInt8.toNat) = true) ∨
      KeccakCollision (o.getCode lsfDependency) LeanSphincsFVerifier.code := by
  obtain ⟨hs, ht, _, _, _, _, pspan, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨_, _, dl, _⟩ := edit_grant image fresh fork sel run
  have digest := digest_law hash genesis head hs ht src dst row bytes 1 dl
  obtain ⟨mem, K, key, ⟨x⟩⟩ := checked.possession nz reusable
  have hid : keyId mem K = keyWord s 68 0 := by
    unfold keyId
    have lt : keyWord s 68 0 < 2^256 := cdw_lt s _
    rw [key.id, toNat_toB256', Nat.mod_eq_of_lt lt]
  have hh : mword mem (K+128) = Nat.toB256 0 := by
    rw [key.depth, reusable]
  have acc := (x.accepts fork (by decide) (by rw [hh, toNat_toB256']; decide) pspan).state x.state
  have prof : profileWord (sto o s.currentTarget) (keyWord s 68 0) = profileOf c (words s o) (keyWord s 68 0) :=
    profileWord_eq hash _ _ _
  rw [hid, key.material, hh, prof, Alike.editHash_eq checked.alike (genesis_code genesis), digest] at acc
  have code := getCode_of_state x.state lsfDependency
  rcases lsf with one | ⟨zero, pins⟩
  · rcases x.lsf_code (by rw [hid]; exact one) with good | clash
    · exact Or.inl (accepts_lsf_at fork (Or.inl ⟨one, code.symm.trans good⟩) acc)
    · rw [code] at clash
      exact Or.inr clash
  · exact Or.inl (accepts_lsf_at fork (Or.inr ⟨zero, pins⟩) acc)

/-- The grant's interpretation obligation (`GrantSound`) holds when the issuer's verifier is
leanSphincs-f and the model's signing oracle for the edit statement is the reference algorithm
over the model's digest. -/
theorem grant_sound_lsf {e : Deadline.Env} (fork : CoveredFork s.benvStat.fork) (route : LsfRoute s b c k)
    (model : ∀ sig, e.signed k.key (.edit (domain s) m.ledger.current.base.era (changeRequest s d m g))
      (grantDeadline s) sig = LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key))
        (be 32 (modelDigest s c m g (replacement s d) 0 (grantDeadline s))) sig) :
    GrantSound s b d c m e k g := by
  intro sig yes
  rw [model]
  exact (accepts_lsf fork route yes).2

/-- The possession proof's interpretation obligation (`PossessionSound`), likewise for the new
key at the state `o` the check ran on. -/
theorem possession_sound_lsf {e : Deadline.Env} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (route : LsfAt s o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0)))
    (model : ∀ sig, e.signed (installed s d).key
      (.possession (domain s) m.ledger.current.base.era (changeRequest s d m g)) (grantDeadline s) sig =
      LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial (installed s d).key))
        (be 32 (modelDigest s c m g (replacement s d) 1 (grantDeadline s))) sig) :
    PossessionSound s o d c m e g := by
  intro sig yes
  rw [model, installed_material image fresh fork sel nz sep run]
  exact (accepts_lsf_at fork route yes).2

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.accepts_lsf_at
#print axioms Blanc.Lift.FlatSafeOwner.Edit.installed_material
#print axioms Blanc.Lift.FlatSafeOwner.Edit.grant_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Edit.possession_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Edit.grant_sound_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Edit.possession_sound_lsf
