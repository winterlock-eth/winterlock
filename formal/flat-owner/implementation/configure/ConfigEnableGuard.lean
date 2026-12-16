import FlatV.ConfigWrite

/-! The checks of the enable branch: `if (_admitted(id) || !_present(id, p)) revert Inactive();`
on the state after the verifier call. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem enableGuard {id survivor enable f n : Nat} {sg signer : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (192+n)) (hid : id < 2^256)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: Nat.toB256 survivor :: sg :: Nat.toB256 enable ::
      Nat.toB256 36 :: signer :: tag :: S) M G) t_052e_c107 (.done (.returned d))) :
    ¬ admittedFlag (sto b s.currentTarget) id ∧ PresentFor b id (proposed s) ∧
    ∃ a m g, a.state = b.state ∧ a.logs = b.logs ∧ Room m (f+192) n ∧ Keeps M m f ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 id :: Nat.toB256 survivor :: sg :: Nat.toB256 enable ::
        Nat.toB256 36 :: signer :: tag :: S) m g) t_058d_c4 (.done (.returned d)) := by
  have p := p0
  ow at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 164) (by decide) rfl p
  have l1 := cfgSilent (k := 164) (by decide) rfl e
  obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := admittedRun fork hid room.wf e
  clear e
  ow at p
  obrto p with h1
  · ow at p
    obtain ⟨_,_,e,p⟩ := cfgEnter (k := 117) (by decide) rfl p
    obtain ⟨m2,_,rfl,r2,k2,at2,_⟩ := copy (sc1.room room) e
    clear e
    ow at p
    obtain ⟨_,_,e,p⟩ := cfgEnter (k := 131) (by decide) rfl p
    have l3 := cfgSilent (k := 131) (by decide) rfl e
    obtain ⟨a3,m3,g3,sa3,sc3,rfl⟩ := presentIdRun fork hid r2.wf at2 e
    clear e
    ow at p
    obr p with h2
    onorm at h1 h2
    have st : a3.state = b.state := sa3.trans sa1
    refine ⟨?_,?_,a3,m3,_,st,?_,sc3.room r2,(sc1.keeps.thenKeep k2 (le_refl _)).thenKeep sc3.keeps (le_refl _),p⟩
    · intro adm
      simp only [adm] at h1
      exact absurd h1 (by decide)
    · rw [← PresentFor.state sa1]
      by_contra np
      simp only [np] at h2
    · exact l3.trans l1
  · ow at p
    obr p with h2
    onorm at h1 h2
    simp [h1] at h2

end Blanc.Lift.FlatSafeOwner.Config
