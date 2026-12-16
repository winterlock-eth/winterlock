import FlatV.SignD6
import FlatV.SignModel

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- A reference check on the model's signature bytes. Only the profile
parameter word, the statement digest and the credential inputs enter. -/
def d6Verify (params key digest index height : Nat) (bytes : List Nat) : Bool :=
  let sig := toU8 bytes
  let root := (Bytes.toB256 (sig.take 32)).toNat
  let seed := (Bytes.toB256 ((sig.drop 32).take 32)).toNat
  decide (params = 0 ∧ 0 < height ∧ height ≤ 64 ∧ index < 2^height ∧
    sig.length = 1240 + 24*height ∧ root ≠ 0 ∧ root % 2^64 = 0 ∧ seed < 2^128 ∧
    key = D6Profile.keyOf root seed ∧
    Wots.sharedComputeRoot WotsEvm.Hk 0x1af00000418 seed index digest (sig.drop 64) = .word root)

theorem D6Valid.verify {p : Profile} {key digest index height : Nat} {sig : Bytes}
    (valid : D6Valid p key digest index height sig) :
    d6Verify p.parameters key digest index height (sig.map UInt8.toNat) = true := by
  obtain ⟨pa,lo,hi,limit,len,root,seed,large,nz,aligned,sd,eq,bytes,rootEq⟩ := valid
  rw [toU8_append,List.append_assoc] at bytes
  have n (a : Nat) : (toU8 (be 32 a)).length = 32 := by rw [toU8_length,be_length]
  have first := congrArg (List.take 32) bytes
  rw [List.take_left' (n _)] at first
  have rest := congrArg (List.drop 32) bytes
  rw [List.drop_left' (n _)] at rest
  have second := congrArg (List.take 32) rest
  rw [List.take_left' (n _)] at second
  simp only [d6Verify,toU8_map,first,second,toB256_toU8_be,toNat_toB256',
    Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt (by omega : seed < 2^256)]
  exact decide_eq_true ⟨pa,lo,hi,limit,len,nz,aligned,sd,eq,rootEq⟩

namespace Sign
/-- The model interprets a D6 key by the reference check; the D6 runtimes are pinned on the
entry state (`D6Pinned`: the built-in verifier, or a configured profile's adapter and
dependency). -/
theorem sound_d6 {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
    {k : Credential} {g : Local.Group} {idx : Nat}
    (fork : CoveredFork s.benvStat.fork) (old : Prior s b c m k g)
    (env : Envelope s b) (height : (voter s b).height ≤ 64)
    (rule : Index s (voter s b) idx)
    (pins : D6Pinned s b (Agile.ident (scheme k.key))
      (profileWord (words s b) (Agile.ident (scheme k.key))))
    (model : e.verify k.key (statementFor s m g k.key idx) =
      d6Verify (profileWord (words s b) (Agile.ident (scheme k.key))).parameters
        (keyMaterial k.key) (modelDigest s c m g) idx (keyHeight k.key)) :
    SoundFor s b c m e k g idx := by
  intro u same kept yes
  have material : keyMaterial k.key < 2^256 := by
    rw [← old.material]
    exact rowView_material_lt s b (row s)
  have depth : keyHeight k.key < 2^8 := by
    rw [← old.height]
    have := (rowView_widths s b (row s)).2.2.1
    unfold voter
    omega
  have small := index64 env.kind height rule
  rw [model]
  exact (d6_accepts fork (pins.keep kept) (fun _ => sto_lt ..) material (Hk_lt _) small depth
    yes).verify

end Sign
end Blanc.Lift.FlatSafeOwner
