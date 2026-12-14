import FlatV.RetireLoad
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def Verified (s : Sevm) (b : Devm) (m : Mem) (key digest idx ptr len : B256) : Prop :=
  let first := probe m key 5
  let second := probe first.2 key 6
  sto b s.currentTarget (kec first.1) % 2^64 = sto b s.currentTarget 0 % 2^64 ∧
  sto b s.currentTarget (kec second.1) % 256 = 0 ∧
  ∃ u, u.getStor = b.getStor ∧ Loaded s u second.2 key digest idx ptr len

theorem verifier_frame {f n : Nat} (space : Room M f (192+(abiSpace+n))) {key digest idx ptr len : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (len :: ptr :: idx :: digest :: key :: tag :: S) M G)
      t_137c_c91 (.returned d)) : Verified s b M key digest idx ptr len ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obrto p with h
  · ow at p
    okec at p
    ow at p
    obr p with h2
    onorm at h h2
    rw [Nat.and_comm, and_64] at h
    rw [Nat.and_comm, and_8] at h2
    onorm at p
    obtain ⟨wf,fp,lo,hi⟩ := space
    obtain ⟨load,g,left,le,keep⟩ := verifier_load (f := f) (n := n) (by
      refine ⟨by mem_disch,?_,lo,hi⟩
      mem_simp
      exact fp) fork p
    refine ⟨⟨?_,?_,_,?_,load⟩,g,left,le,?_⟩
    · have lo (x : Nat) : x % 2^64 % 2^256 = x % 2^64 := by omega
      simp only [Nat.reducePow] at lo h
      rw [lo] at h
      exact h.symm
    · have lo (x : Nat) : x % 2^8 % 2^256 = x % 2^8 := by omega
      simp only [Nat.reducePow] at lo h2
      rw [lo] at h2
      exact h2
    · funext a
      simp only [afterSload_getStor]
    · intro i l u
      rw [keep i l u]
      unfold mword
      mem_simp
  · ow at p
    obr p with ok
    exact (h (eqCheck_ne_zero ok)).elim

theorem verifier_binding {n : Nat} (space : Space M (192+(abiSpace+n))) {key digest idx ptr len : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (len :: ptr :: idx :: digest :: key :: tag :: S) M G)
      t_137c_c91 (.returned d)) : Verified s b M key digest idx ptr len ∧ Space d.memory n := by
  obtain ⟨_,room⟩ := space
  obtain ⟨verified,_,ready,_⟩ := verifier_frame room fork run
  exact ⟨verified,_,ready⟩

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.verifier_binding
