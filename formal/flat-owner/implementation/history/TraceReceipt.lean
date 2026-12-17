import FlatV.TraceAll
import FlatV.AllEncoding
import FlatV.EditLsf
import FlatV.ResetLsf

/-! The verifier answers of the two edit signatures as `Accepts` facts at the state each check ran
on, with the digest the bytecode computed (`Encoding.compiled`). `grant_lsf` and `possession_lsf`
state the same checks with the model's digest and a Keccak-collision alternative; here the code
identity is a premise of the caller (`Signed.verify`), as the old `Pinned`. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}

/-- The issuer's verifier accepted the grant bytes for its key material and the compiled edit
digest, on a state with the entry's storage and code. -/
theorem grant_accepts (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (src : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g)) (kind : Agile.kind (scheme k.key) = false) :
    Accepts s b (Agile.ident (scheme k.key)) (keyProfile s b c k) (Nat.toB256 (keyMaterial k.key))
      (Nat.toB256 (editHash s b 0 (grantDeadline s))) (Nat.toB256 0) (Nat.toB256 0) (grantBytes s) := by
  obtain ⟨hs, _, _, _, _, gspan, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨_, _, _, answer⟩ := edit_grant image fresh fork sel run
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
  rw [hid, hmat, hh, prof] at acc
  exact acc

/-- A new reusable key's verifier accepted the possession bytes for the submitted material and the
compiled possession digest, on the state `o` the check ran on. -/
theorem possession_accepts (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (nz : keyWord s 68 0 ≠ 0) (reusable : keyWord s 68 128 = 0)
    (checked : Checked s b o) (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) :
    Accepts s o (keyWord s 68 0) (profileOf c (words s o) (keyWord s 68 0)) (Nat.toB256 (keyWord s 68 32))
      (Nat.toB256 (editHash s b 1 (grantDeadline s))) (Nat.toB256 0) (Nat.toB256 0) (possessionBytes s) := by
  obtain ⟨_, _, _, _, _, _, pspan, _⟩ := edit_bounds image fresh fork sel run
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
  rw [hid, key.material, hh, prof, Alike.editHash_eq checked.alike (genesis_code genesis)] at acc
  exact acc

end Blanc.Lift.FlatSafeOwner.Edit

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State}

/-- Tie the statement and signature to the actual compiled signing role.
The signer and the signed plan or request are fixed by the model pre-state. -/
inductive Binding (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) :
    Key → Agile.Statement → Sig → Encoding.Role → Prop where
  | issue {k g} (sel : cdw s 0 / 2^224 = Edit.selector)
      (found : Agile.row m (actor s) = some (k,g))
      (old : Edit.Prior s b c m k g)
      (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s) :
      Binding s b d c m k.key (.edit (domain s) m.ledger.current.base.era (Edit.changeRequest s d m g))
        ((Edit.grantBytes s).map UInt8.toNat) .grant
  | possess {k g} (sel : cdw s 0 / 2^224 = Edit.selector)
      (found : Agile.row m (actor s) = some (k,g))
      (old : Edit.Prior s b c m k g)
      (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s)
      (installed : Edit.replacement s d = some (Edit.installed s d)) :
      Binding s b d c m (Edit.installed s d).key
        (.possession (domain s) m.ledger.current.base.era (Edit.changeRequest s d m g))
        (Edit.bytesAt s 292) .possession
  | release {k g} (sel : cdw s 0 / 2^224 = Reset.selector)
      (found : Agile.row m (actor s) = some (k,g)) (old : Reset.Signer s b c m k g) :
      Binding s b d c m k.key (.reset .release (Reset.consent s m))
        ((Reset.releaseBytes s).map UInt8.toNat) .release
  | accept {k g} (sel : cdw s 0 / 2^224 = Reset.selector)
      (found : Agile.row m (actor s) = some (k,g)) (old : Reset.Signer s b c m k g) :
      Binding s b d c m (Reset.plan s).key (.reset .accept (Reset.consent s m))
        ((Reset.acceptBytes s).map UInt8.toNat) .accept

def Verified (k : Key) (digest : Nat) (sig : Sig) :=
  sig.length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k)) (be 32 digest) sig = true

/-- Evidence kept after the signing key and the adapter may have disappeared.
It uses the historical digest, which includes the signed deadline, and the
signature bytes. -/
def Receipt (dom : Agile.Domain) : Agile.Provenance.Evidence := fun m k stmt sig =>
  ∃ (s : Sevm) (b d : Devm) (c : Codec) (role : Encoding.Role),
    domain s = dom ∧ s.code = code ∧ Exec.FreshEntry s b ∧ CoveredFork s.benvStat.fork ∧
    Nonempty (Exec 0 s b (.ok d)) ∧ Binding s b d c m k stmt sig role ∧
    Verified k (Encoding.compiled s b role) sig

/-- A verifier's acceptance at a state where the profile is leanSphincs-f (`LsfAt`: built-in
profile 1 with the verified runtime at its pinned address, or a configured profile with
`LsfPins`) is a reference verification. -/
theorem verify {a : Devm} {id : Nat} {p : Profile} {key digest : Nat} {bytes : Bytes} {k : Key}
    (fork : CoveredFork s.benvStat.fork) (route : Edit.LsfAt s a id p) (material : keyMaterial k = key)
    (acc : Accepts s a id p (Nat.toB256 key) (Nat.toB256 digest) (Nat.toB256 0) (Nat.toB256 0) bytes) :
    Verified k digest (bytes.map UInt8.toNat) := by
  obtain ⟨len,yes⟩ := Edit.accepts_lsf_at fork route acc
  rw [← material] at yes
  exact ⟨(List.length_map _).trans len,yes⟩

end Blanc.Lift.FlatSafeOwner.Signed
