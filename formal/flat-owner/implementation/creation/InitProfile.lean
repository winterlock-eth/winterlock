import FlatV.InitHash
import FlatV.InitArgs
import FlatV.PresenceInstructions

/-! The checks `_announce` makes on the genesis profile: its ID, whether it is
built in, whether its verifier's code is present, and `_keep`, which stores
nothing for a built-in profile. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps extHash hash_step)
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/-- `Profiles.id(first)`: some word, computed in fresh memory. Its value is
not needed: `_announce` compares it with the genesis profile ID. -/
theorem profileId (room : Room M 576 (256+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 384 :: tag :: S) M G) t_03f4_c25 (.returned d)) :
    ∃ x m gas, d = St b (x :: S) m gas ∧ Room m (576+256) n ∧ Keeps M m 576 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  settle p
  simp only [fp] at p
  settle p
  okec at p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,_,rfl,⟨by mem_disch,by mem_simp,by omega,by omega⟩,?_⟩
  intro i l u
  unfold mword
  mem_simp

/-- `Profiles.builtin(LEAN_SPHINCS_F)` is 1. -/
theorem builtinLsf
    (run : SFunc.Run prog s (St b (Nat.toB256 Flat.Storage.lsfId :: tag :: S) M G) t_078d_c20 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 1 :: S) M gas := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨hc,_,p⟩
  · ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact ⟨_,rfl⟩
  · exact absurd hc (by decide)

/-- The genesis profile's verifier (`Profiles.LEAN_SPHINCS_F_VERIFIER`) and its code hash. -/
def verifier : Nat := 0x065259C4799A415065184B1e4d622517859A2adf
def verifierHash : Nat := 0x60a94c675161265d45f3343d1dc0f9eae885633695bbbb2d7c27efc2a26a8579

theorem verifier_eq : verifier = (Flat.Storage.builtinProfile 1).dependency ∧
    verifierHash = (Flat.Storage.builtinProfile 1).dependencyRuntime := ⟨rfl,rfl⟩

/-- `_present(LEAN_SPHINCS_F, first)` for the built-in descriptor at 0x180:
it returns a flag that is set only if the verifier's code hash is the one
the descriptor names. EXTCODEHASH warms the account and changes nothing else. -/
theorem present (wf : Mem.Wf M)
    (depAt : mword M 448 = Nat.toB256 verifier) (runtimeAt : mword M 480 = Nat.toB256 verifierHash)
    (run : SFunc.Run prog s (St b (Nat.toB256 384 :: Nat.toB256 Flat.Storage.lsfId :: tag :: S) M G)
      t_0493_c13 (.returned d)) :
    ∃ c w m gas, d = St c (w :: S) m gas ∧ c.state = b.state ∧ c.logs = b.logs ∧
      Mem.Wf m ∧ (∀ i, mword m i = mword M i) ∧
      (w ≠ 0 → extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash) := by
  unfold mword at depAt runtimeAt
  have p := run.cut
  ow at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 20) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinLsf call
  ow at p
  rcases ric_branch p with ⟨hc,_,p⟩ | ⟨_,_,p⟩
  · exact absurd hc (by decide)
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  have logs := Ninst.logs_of_logSilent_any (by decide) step
  obtain ⟨a,_,same,rfl⟩ := hash_step step
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm
  simp only [read_snd,read_extend,depAt,runtimeAt,List.set]
  have mask : (Nat.toB256 115792089237316195423570985010149409490600887583844248872173867027569062182911 &&&
      Nat.toB256 verifier) = Nat.toB256 verifier := by
    rw [and_eq,show 115792089237316195423570985010149409490600887583844248872173867027569062182911 % 2^256 =
      2^160 - 1 by decide,Nat.and_comm,and_low_mask,show verifier % 2^256 % 2^160 = verifier by decide]
  refine ⟨a,_,_,_,rfl,same,logs,by mem_disch,?_,?_⟩
  · intro i
    unfold mword
    mem_simp
  intro ok
  have e := eqCheck_ne_zero ok
  rw [mask] at e
  exact e

/-- `_keep(LEAN_SPHINCS_F, first)` stores nothing: the profile is built in. -/
theorem keep {x : B256}
    (run : SFunc.Run prog s (St b (x :: Nat.toB256 Flat.Storage.lsfId :: tag :: S) M G)
      t_04d3_c14 (.returned d)) :
    ∃ gas, d = St b S M gas := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,call,p⟩ := Member.call (k := 20) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinLsf call
  ow at p
  obrto p with hc
  · exact absurd hc (by decide)
  · ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    exact ⟨_,rfl⟩

end Blanc.Lift.Init.Member
