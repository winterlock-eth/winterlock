import FlatV.TraceAll
import FlatV.AllEncoding
import FlatV.EditLsf
import FlatV.ResetLsf

namespace Blanc.Lift.FlatSafeOwner.Signed
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
open Flat.Agile.Provenance
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}

/-- Identity of the reusable adapter and verifier only for actual
matching replies by the profile selected at this historical call. -/
def Pinned (s : Sevm) (b : Devm) (id : Nat) : Prop :=
  let p := evmProfile s b id
  ∀ (u : Devm) input, u.getStor = b.getStor → ProfileMatches u p →
    StaticAnswered s u (Nat.toB256 p.adapter).toAdr input (toU8 (be 32 1)) → LsfPins s u p

/-- Tie the statement and signature to the actual compiled signing role.
The signer and the signed plan or request are fixed by the model pre-state. -/
inductive Binding (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) :
    Key → Agile.Statement → Sig → Encoding.Role → Prop where
  | issue {k g} (sel : cdw s 0 / 2^224 = Edit.selector)
      (found : Agile.row m (actor s) = some (k,g))
      (old : Edit.Prior s b c m k g)
      (bytes : Edit.keyBytes (Edit.replacement s d) = Edit.editKeyBytes s) :
      Binding s b d c m k.key (.edit (domain s) m.ledger.current.base.era (Edit.changeRequest s d m g))
        (Edit.bytesAt s 260) .grant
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
      Binding s b d c m k.key (.reset .release (Reset.consent s m)) (Edit.bytesAt s 164) .release
  | accept {k g} (sel : cdw s 0 / 2^224 = Reset.selector)
      (found : Agile.row m (actor s) = some (k,g)) (old : Reset.Signer s b c m k g) :
      Binding s b d c m (Reset.plan s).key (.reset .accept (Reset.consent s m)) (Edit.bytesAt s 196) .accept

def Verified (k : Key) (digest : Nat) (sig : Sig) :=
  sig.length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k)) (be 32 digest) sig = true

/-- Evidence kept after the signing key and the adapter may have disappeared.
It uses the historical digest and signature bytes. -/
def Receipt (dom : Agile.Domain) : Agile.Provenance.Evidence := fun m k stmt sig =>
  ∃ (s : Sevm) (b d : Devm) (c : Codec) (role : Encoding.Role),
    domain s = dom ∧ s.code = code ∧ Exec.FreshEntry s b ∧ CoveredFork s.benvStat.fork ∧
    Nonempty (Exec 0 s b (.ok d)) ∧ Binding s b d c m k stmt sig role ∧
    Verified k (Encoding.compiled s b role) sig

theorem verify {a : Edit.SigningKey} {digest field : Nat} {key : Key}
    (material : a.material = keyMaterial key) (pins : Pinned s b a.id)
    (check : Config.LsfCheck s b a digest field) :
    Verified key digest (Edit.bytesAt s field) := by
  obtain ⟨after,same,matched,reply,good⟩ := check
  obtain ⟨len,yes⟩ := good (pins after _ same matched reply)
  rw [material] at yes
  exact ⟨List.length_map _ |>.trans len,yes⟩

end Blanc.Lift.FlatSafeOwner.Signed
