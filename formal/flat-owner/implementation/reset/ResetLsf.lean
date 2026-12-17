import FlatV.ResetGrant
import FlatV.AdapterLsf

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b d : Devm}

/-- Starting at PC zero of the owner, each of the two reset proofs verifies as a
leanSphincs-f signature of the model's digest for its role and deadline, when that role's
verifier is leanSphincs-f (built-in profile 1, or a configured profile with `LsfPins`), or
the code at the pinned address collides with the verified image. The two profiles can
differ; the acceptance's is read at the state its check ran on. -/
theorem reset_lsf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    {c : Codec} {m : Agile.State} {k : Credential} {g : Local.Group}
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (gh : GenesisHead c)
    (rep : RepAt c (words s b) m (actor s) (scheme k.key))
    (row : Agile.row m (actor s) = some (k,g))
    (history : ∃ p, Agile.Run (domain s) (Agile.initial p) m) :
    ((builtinCode (Agile.ident (scheme k.key)) = 1 ∨
        (builtinCode (Agile.ident (scheme k.key)) = 0 ∧ LsfPins s b (keyProfile s b c k))) →
      ((releaseBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (keyMaterial k.key))
        (be 32 (modelDigest s c m g 0 (releaseDeadline s))) ((releaseBytes s).map UInt8.toNat) = true) ∨
      KeccakCollision (b.getCode lsfDependency) LeanSphincsFVerifier.code) ∧
    ∃ u : Devm, Observed b u ∧
      ((builtinCode (cdw s 100) = 1 ∨
          (builtinCode (cdw s 100) = 0 ∧ LsfPins s u (profileOf c (words s u) (cdw s 100)))) →
        ((acceptBytes s).length = 4660 ∧ LeanSphincsF.verify LsfEvm.Hk (be 32 (cdw s 132))
          (be 32 (modelDigest s c m g 1 (acceptDeadline s))) ((acceptBytes s).map UInt8.toNat) = true) ∨
        KeccakCollision (u.getCode lsfDependency) LeanSphincsFVerifier.code) := by
  have auth := (reset image fresh fork sel run).1
  obtain ⟨k',g',found,sign⟩ := signer hash genesis gh rep history auth
  rw [row] at found
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
  obtain ⟨x⟩ := acceptance auth
  refine ⟨?_,x.row,⟨x.stor,x.code⟩,?_⟩
  · intro lsf
    obtain ⟨row',mem,f,f1,z,y,same,_,at_,⟨v⟩⟩ := auth.release
    obtain ⟨hid,acc⟩ := release_payload fork auth hash sign data same at_ v
    rcases lsf with one | ⟨zero,pins⟩
    · have codeSame := getCode_of_state (v.state.trans same) lsfDependency
      rcases v.lsf_code (by rw [hid]; exact one) with code | clash
      · exact Or.inl (accepts_lsf fork (Or.inl ⟨one,codeSame ▸ code⟩) acc)
      · exact Or.inr (codeSame ▸ clash)
    · exact Or.inl (accepts_lsf fork (Or.inr ⟨zero,pins⟩) acc)
  · intro lsf
    obtain ⟨v⟩ := x.verified
    obtain ⟨hid,acc⟩ := accept_payload fork auth x hash genesis sign data v
    rcases lsf with one | ⟨zero,pins⟩
    · have codeSame := getCode_of_state v.state lsfDependency
      rcases v.lsf_code (by rw [hid]; exact one) with code | clash
      · exact Or.inl (accepts_lsf (k := managerKey s) fork (Or.inl ⟨one,codeSame ▸ code⟩) acc)
      · exact Or.inr (codeSame ▸ clash)
    · exact Or.inl (accepts_lsf (k := managerKey s) fork (Or.inr ⟨zero,pins⟩) acc)

end Blanc.Lift.FlatSafeOwner.Reset
