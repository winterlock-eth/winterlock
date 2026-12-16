import FlatV.BuiltinD6
import FlatV.ProfileMemory

/-! `Profiles.checkBuiltin` (entry 141): the built-in profile's constants are laid
out (entry 186), the pinned verifier's code hash is checked (`EXTCODEHASH` of the
pinned dependency against the pinned runtime hash), then code 1 (leanSPHINCS-f),
code 2 (original leanSPHINCS) or any other code (WOTS D6) runs its own tests and
calls the pinned verifier. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem getStor_of_state {a : Devm} (h : a.state = b.state) : a.getStor = b.getStor := by
  unfold Devm.getStor Devm.getAcct
  rw [h]

theorem getCode_of_state {a : Devm} (h : a.state = b.state) (x : Adr) : a.getCode x = b.getCode x := by
  unfold Devm.getCode Devm.getAcct
  rw [h]

/-- `checkBuiltin` returned true for code `c`: the pinned verifier has its pinned
code hash, and the code's own tests and verifier call passed. -/
structure BuiltinAsked (s : Sevm) (b : Devm) (c : Nat) (key digest idx height ptr len : B256) : Prop where
  hash : extHash b (Nat.toB256 (builtinProfile c).dependency).toAdr =
    Nat.toB256 (builtinProfile c).dependencyRuntime
  lsf : c = 1 → LsfAsked s b (Nat.toB256 (builtinProfile c).dependency) key digest idx height ptr len
  original : c = 2 → OriginalAsked s b (Nat.toB256 (builtinProfile c).dependency) key digest idx height ptr len
  d6 : c ≠ 1 → c ≠ 2 → D6Asked s b (Nat.toB256 (builtinProfile c).dependency) key digest idx height ptr len

theorem mask_dep (c : Nat) :
    Nat.toB256 1461501637330902918203684832716283019655932542975 &&& Nat.toB256 (builtinProfile c).dependency =
      Nat.toB256 (builtinProfile c).dependency := by
  have bound : (builtinProfile c).dependency < 2^160 := by
    unfold builtinProfile; split
    · decide
    split <;> decide
  rw [and_eq, Nat.mod_eq_of_lt (by decide : 1461501637330902918203684832716283019655932542975 < 2^256),
    Nat.mod_eq_of_lt (by omega : (builtinProfile c).dependency < 2^256), mask160, Nat.mod_eq_of_lt bound]

theorem code_is {k c : Nat} (hk : k < 256) (hc : c < 256)
    (h : Nat.toB256 k - (Nat.toB256 255 &&& Nat.toB256 c) = Nat.toB256 0) : c = k := by
  rw [low8', toNat_toB256', Nat.mod_eq_of_lt (by omega : c < 2^256), Nat.mod_eq_of_lt hc, sub_eq] at h
  have e := congrArg B256.toNat h
  rw [toNat_toB256', toNat_toB256'] at e
  simp only [Nat.reducePow] at e
  omega

theorem code_not {k c : Nat} (hk : k < 256) (hc : c < 256)
    (h : Nat.toB256 k - (Nat.toB256 255 &&& Nat.toB256 c) ≠ Nat.toB256 0) : c ≠ k := by
  intro e
  apply h
  rw [low8', toNat_toB256', Nat.mod_eq_of_lt (by omega : c < 2^256), Nat.mod_eq_of_lt hc, sub_eq, e]
  apply toB256_congr
  simp only [Nat.reducePow]
  omega

theorem builtinCheck {c f n : Nat} {len ptr height idx digest key : B256} (fork : CoveredFork s.benvStat.fork)
    (hc : c < 256) (room : Room M f (576 + (askSpace + n)))
    (run : SFunc.Run prog s (St b (len :: ptr :: height :: idx :: digest :: key :: Nat.toB256 c :: tag :: S) M G)
      t_306b_c141 (.returned d)) (ok : Good d) :
    BuiltinAsked s b c key digest idx height ptr len ∧ d.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 186) (by decide) rfl p
  obtain ⟨m1,g1,r1,k1,at1,rfl⟩ := builtinProfileRun (n := askSpace + n) hc room e
  clear e
  ow at p
  have hi1 := r1.high
  unfold askSpace at hi1
  have w1 := r1.wf
  onorm at p
  simp only [read_snd] at p
  mem_simp at p
  rw [show 96 + (f + 384) = f + 384 + 96 by omega, show 64 + (f + 384) = f + 384 + 64 by omega] at p
  have e1 : (m1.read (f + 384 + 96) 32).1.toB256 = _ := at1.dependencyRuntime
  have e2 : (m1.read (f + 384 + 64) 32).1.toB256 = _ := at1.dependency
  rw [e1, e2] at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨a,gas,sa,rfl⟩ := hash_step step
  ow at p
  otrue p with hh using ok
  rw [mask_dep] at hh
  have hash := eqCheck_ne_zero hh
  simp only [List.set] at p
  let M' := (m1.extend (f + 384 + 96) 32).extend (f + 384 + 64) 32
  have room' : Room M' (f + 576) (askSpace + n) := ⟨by mem_disch, by unfold M'; mem_simp; exact r1.free,
    r1.low, r1.high⟩
  have keep' : Keeps M M' f := fun i lo hi => by
    unfold M' mword
    mem_simp
    exact k1 i lo hi
  have dep : mword M' (f + 384 + 64) = Nat.toB256 (builtinProfile c).dependency := by
    unfold M' mword
    mem_simp
    exact e2
  ow at p
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · have c1 : c = 1 := code_is (by decide) hc h1
    subst c1
    obtain ⟨asked,st,cd,g,rm,le,kp⟩ := lsfCheck fork room' (by omega) p ok
    rw [dep] at asked
    refine ⟨⟨hash,fun _ => ⟨asked.index,asked.height,asked.length,asked.asked.state sa⟩,
      fun h => absurd h (by decide),fun h => absurd rfl h⟩,
      st.trans (getStor_of_state sa),fun x hx => ?_,g,rm,by omega,keep'.thenKeep kp (by omega)⟩
    rw [← getCode_of_state sa x] at hx ⊢
    exact cd x hx
  · have c1 : c ≠ 1 := code_not (by decide) hc h1
    ow at p
    rcases ric_branch p with ⟨h2,_,p⟩ | ⟨h2,_,p⟩
    · have c2 : c = 2 := code_is (by decide) hc h2
      subst c2
      obtain ⟨asked,st,cd,g,rm,le,kp⟩ := originalCheck (q := f + 384) fork room' (by omega) (by omega) p ok
      rw [dep] at asked
      refine ⟨⟨hash,fun h => absurd h (by decide),
        fun _ => ⟨asked.index,asked.height,asked.length,asked.asked.state sa⟩,fun _ h => absurd rfl h⟩,
        st.trans (getStor_of_state sa),fun x hx => ?_,g,rm,by omega,keep'.thenKeep kp (by omega)⟩
      rw [← getCode_of_state sa x] at hx ⊢
      exact cd x hx
    · have c2 : c ≠ 2 := code_not (by decide) hc h2
      obtain ⟨asked,st,cd,g,rm,le,kp⟩ := d6Check (q := f + 384) fork room' (by omega) (by omega) p ok
      rw [dep] at asked
      refine ⟨⟨hash,fun h => absurd h c1,fun h => absurd h c2,fun _ _ =>
        ⟨asked.depth,asked.index,asked.length,asked.seed,asked.root,asked.aligned,asked.key,asked.asked.state sa⟩⟩,
        st.trans (getStor_of_state sa),fun x hx => ?_,g,rm,by omega,keep'.thenKeep kp (by omega)⟩
      rw [← getCode_of_state sa x] at hx ⊢
      exact cd x hx

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.builtinCheck
