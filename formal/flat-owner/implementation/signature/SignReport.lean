import FlatV.SignMember
import FlatV.SignLeaf
import FlatV.SignLsf

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false

def selectors : List Nat := [0x1626ba7e,0x20c13b0b]

theorem selector_bind (s : Sevm) : Selector s ↔ cdw s 0 / 2^224 ∈ selectors := by
  simp [Selector,selectors]

/-- At height zero the ABI index is zero. The pinned leanSPHINCS-f runtimes (the built-in
verifier called in place, or a configured profile's adapter and dependency) then discharge this
role with the reference verifier. -/
theorem sound_lsf {s : Sevm} {b : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
    {k : Credential} {g : Local.Group} {idx : Nat}
    (fork : CoveredFork s.benvStat.fork) (old : Prior s b c m k g)
    (reusable : Agile.kind (scheme k.key) = false) (rule : Index s (voter s b) idx)
    (pins : LsfPinned s b (Agile.ident (scheme k.key))
      (profileWord (words s b) (Agile.ident (scheme k.key))))
    (model : e.verify k.key (statementFor s m g k.key idx) =
      LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key)) (be 32 (modelDigest s c m g))) :
    SoundFor s b c m e k g idx := by
  have height : keyHeight k.key = 0 := by
    cases key : k.key <;> simp [key,scheme,Agile.kind,keyHeight] at reusable ⊢
  have zero := (rule.resolve_right (fun tree => tree.1 (old.height.trans height))).2.2
  subst idx
  intro u same kept yes
  rw [height] at yes
  have material : keyMaterial k.key < 2^256 := by
    rw [← old.material]
    exact rowView_material_lt s b (row s)
  rw [model]
  exact (lsf_accepts fork (pins.keep kept) material (Hk_lt _) yes).2

end Blanc.Lift.FlatSafeOwner.Sign
#print axioms Blanc.Lift.FlatSafeOwner.Sign.selector_bind
#print axioms Blanc.Lift.FlatSafeOwner.Sign.dispatch
#print axioms Blanc.Lift.FlatSafeOwner.Sign.versionRun
#print axioms Blanc.Lift.FlatSafeOwner.Sign.split
#print axioms Blanc.Lift.FlatSafeOwner.Sign.digest
#print axioms Blanc.Lift.FlatSafeOwner.Sign.nonceGuard
#print axioms Blanc.Lift.FlatSafeOwner.Sign.envelope
#print axioms Blanc.Lift.FlatSafeOwner.Sign.rights
#print axioms Blanc.Lift.FlatSafeOwner.Sign.index
#print axioms Blanc.Lift.FlatSafeOwner.Sign.index64
#print axioms Blanc.Lift.FlatSafeOwner.Sign.approval
#print axioms Blanc.Lift.FlatSafeOwner.Sign.verify
#print axioms Blanc.Lift.FlatSafeOwner.Sign.signed_path
#print axioms Blanc.Lift.FlatSafeOwner.Sign.signed
#print axioms Blanc.Lift.FlatSafeOwner.Sign.tree_transaction
#print axioms Blanc.Lift.FlatSafeOwner.Sign.signed_leaf
#print axioms Blanc.Lift.FlatSafeOwner.Sign.leaf_unique
#print axioms Blanc.Lift.FlatSafeOwner.Sign.row_decoded
#print axioms Blanc.Lift.FlatSafeOwner.Sign.prior
#print axioms Blanc.Lift.FlatSafeOwner.Sign.digest_eq
#print axioms Blanc.Lift.FlatSafeOwner.Sign.model_check
#print axioms Blanc.Lift.FlatSafeOwner.Sign.counted
#print axioms Blanc.Lift.FlatSafeOwner.Sign.signed_bridge
#print axioms Blanc.Lift.FlatSafeOwner.Sign.member_bridge
#print axioms Blanc.Lift.FlatSafeOwner.Sign.signed_lsf
#print axioms Blanc.Lift.FlatSafeOwner.Sign.sound_lsf
#eval Blanc.Lift.FlatSafeOwner.Sign.selectors
