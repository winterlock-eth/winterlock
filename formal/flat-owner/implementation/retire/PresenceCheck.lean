import FlatV.RowEra
import FlatV.ExtCopy
import FlatV.PresenceInstructions
import Blanc.Lift.WalkKitSupport

/-! `Profiles._plain`, `Profiles.present` and `FlatOwner._present`: every exit,
including the empty-dependency path, both code-size short circuits and the
EIP-7702 refusal. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `mnorm` of DigestHash, under its own name: rewrite with the given facts,
read through writes and normalize words until nothing changes. -/
syntax "pnorm " "[" Lean.Parser.Tactic.simpLemma,* "]" " at " ident : tactic

macro_rules
  | `(tactic| pnorm [$hs,*] at $h:ident) =>
    `(tactic| repeat (first
        | (simp only [$hs,*, Nat.add_assoc, Nat.reduceAdd] at $h:ident)
        | (mem_simp at $h:ident)
        | (onorm at $h:ident)))

theorem headByte (wf : Mem.Wf M) (c : UInt8) :
    List.getD (Bytes.toB256 ((M.write 0 [c]).read 0 32).1).toBytes 0 0 = c := by
  rw [Bytes.toBytes_toB256_of_length (by simp only [Mem.read,Array.sliceD_eq_map,List.length_map,
    List.length_range]), show (32:Nat) = 1 + 31 from rfl, read_split,
    read_write_self wf (show 1 = [c].length from rfl)]
  rfl

theorem u8_toB256 (c : UInt8) : UInt8.toB256 c = Nat.toB256 c.toNat := by
  have h := uint8_toB256 c.toNat c.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem byte_ef (c : UInt8) : c.toNat = 239 ↔ c = 0xef :=
  ⟨fun h => UInt8.toNat_inj.mp (h.trans rfl), fun h => by rw [h]; rfl⟩

theorem plainRun {x : B256} (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (run : SFunc.Run prog s (St b (x :: tag :: S) M G) t_3c51_c159 (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Scratch M m ∧
      d = St a (Nat.toB256 (if Plain b x.toAdr then 1 else 0) :: S) m g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_extcodesize fork step
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_extcodecopy fork step
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    simp only [getCode_warm, codeHead_slice] at eq
    rw [headByte wf, u8_toB256] at eq
    onorm at eq
    cases eq
    have size := UInt8.toNat_lt (codeHead (b.getCode x.toAdr))
    refine ⟨_,_,gas,by simp only [temporalAccountAccessBase_state],⟨by mem_disch,?_⟩,St.congrStack ?_⟩
    · intro i lo
      unfold mword
      rw [read_snd, read_extend, read_write_disj wf (Or.inr (by simp only [List.length_cons, List.length_nil]; omega))]
    · simp only [List.set]
      congr 2
      apply flag_iff
      unfold Plain
      rw [Nat.mod_eq_of_lt (by omega), byte_ef]
      exact ⟨fun e => ⟨h,e⟩, fun e => e.2⟩
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    cases eq
    refine ⟨_,_,gas,by simp only [temporalAccountAccessBase_state],Scratch.refl wf,St.congrStack ?_⟩
    simp only [List.set]
    rw [ite_eq_right (fun h' => h'.1 h)]


theorem eqWord (x y : B256) : (x =? y) = Nat.toB256 (if x = y then 1 else 0) := by
  show B256.eqCheck x y = _
  unfold B256.eqCheck
  split <;> rfl

/-- Close `Scratch m X` where `X` is a chain of reads and extensions over the
memory that the given proof reaches. -/
macro "scr " sc:term : tactic =>
  `(tactic| ((repeat (first | apply Scratch.read | apply Scratch.extend)); exact $sc))

theorem Scratch.extend {M m : Mem} (h : Scratch M m) (i n : Nat) : Scratch M (m.extend i n) :=
  ⟨by have := h.wf; mem_disch, fun j lo => by unfold mword; rw [read_extend]; exact h.same j lo⟩

theorem Scratch.read {M m : Mem} (h : Scratch M m) (i n : Nat) : Scratch M (m.read i n).2 :=
  ⟨by have := h.wf; mem_disch, fun j lo => by unfold mword; rw [read_snd, read_extend]; exact h.same j lo⟩

theorem mask160 (n : Nat) : 1461501637330902918203684832716283019655932542975 &&& n = n % 2^160 := by
  rw [Nat.and_comm]; exact and_160 n

open Flat.Storage (Profile) in
/-- A `Profile memory` at `p`: its six words, the two addresses within 160 bits. -/
structure ProfileAt (M : Mem) (p : Nat) (q : Profile) : Prop where
  lo : 128 ≤ p
  hi : p + 192 < 2^256
  adapter : mword M p = Nat.toB256 q.adapter
  runtime : mword M (p+32) = Nat.toB256 q.runtime
  dependency : mword M (p+64) = Nat.toB256 q.dependency
  dependencyRuntime : mword M (p+96) = Nat.toB256 q.dependencyRuntime
  parameters : mword M (p+128) = Nat.toB256 q.parameters
  oneTime : mword M (p+160) = Nat.toB256 (if q.oneTime then 1 else 0)
  adapterBound : q.adapter < 2^160
  dependencyBound : q.dependency < 2^160

/-- Words at or above 64 carry over a scratch-only change. -/
theorem ProfileAt.scratch {M m : Mem} {p : Nat} {q : Flat.Storage.Profile} (h : ProfileAt M p q)
    (sc : Scratch M m) : ProfileAt m p q :=
  { h with
    adapter := (sc.same _ (by have := h.lo; omega)).trans h.adapter
    runtime := (sc.same _ (by have := h.lo; omega)).trans h.runtime
    dependency := (sc.same _ (by have := h.lo; omega)).trans h.dependency
    dependencyRuntime := (sc.same _ (by have := h.lo; omega)).trans h.dependencyRuntime
    parameters := (sc.same _ (by have := h.lo; omega)).trans h.parameters
    oneTime := (sc.same _ (by have := h.lo; omega)).trans h.oneTime }

/-- `Profiles.present(p)`: the adapter is plain code of the pinned hash, and the
dependency is either absent with a zero pin or plain code of its pinned hash. -/
def ProfilePresent (b : Devm) (q : Flat.Storage.Profile) : Prop :=
  Plain b (Nat.toB256 q.adapter).toAdr ∧ extHash b (Nat.toB256 q.adapter).toAdr = Nat.toB256 q.runtime ∧
  ((q.dependency = 0 ∧ q.dependencyRuntime % 2^256 = 0) ∨
   (q.dependency ≠ 0 ∧ Plain b (Nat.toB256 q.dependency).toAdr ∧
     extHash b (Nat.toB256 q.dependency).toAdr = Nat.toB256 q.dependencyRuntime))

instance (b : Devm) (q : Flat.Storage.Profile) : Decidable (ProfilePresent b q) := by
  unfold ProfilePresent; infer_instance

theorem presentRun {ptr : Nat} {q : Flat.Storage.Profile} (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: tag :: S) M G) t_3464_c194 (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Scratch M m ∧
      d = St a (Nat.toB256 (if ProfilePresent b q then 1 else 0) :: S) m g := by
  have hi := at_.hi
  have lo := at_.lo
  have ab := at_.adapterBound
  have db := at_.dependencyBound
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := enter (k := 159) (by decide) rfl p
  have a0 : (M.read ptr 32).1.toB256 = Nat.toB256 q.adapter := at_.adapter
  rw [a0] at e
  obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := plainRun fork (by mem_disch) e
  have sc1' := (Scratch.refl wf).read ptr 32 |>.trans sc1
  have at1 := at_.scratch sc1'
  clear e
  ow at p
  have r0 : (m1.read ptr 32).1.toB256 = Nat.toB256 q.adapter := at1.adapter
  have r1 : (m1.read (ptr+32) 32).1.toB256 = Nat.toB256 q.runtime := at1.runtime
  have r2 : (m1.read (ptr+64) 32).1.toB256 = Nat.toB256 q.dependency := at1.dependency
  have r3 : (m1.read (ptr+96) 32).1.toB256 = Nat.toB256 q.dependencyRuntime := at1.dependencyRuntime
  have am := Nat.mod_eq_of_lt ab
  have dm := Nat.mod_eq_of_lt db
  have dlt : q.dependency < 2^256 := by omega
  obrto p with h1
  · ow at p
    pnorm [r0, r1, mask160, am] at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨a2,_,sa2,rfl⟩ := hash_step step
    rw [extHash_state sa1] at p
    ow at p
    rw [eqWord (extHash b (Nat.toB256 q.adapter).toAdr)] at p
    onorm at h1 p
    obrto p with h2
    · ow at p
      pnorm [r2, mask160, dm, Nat.mod_eq_of_lt dlt] at p
      onorm at h2
      rcases ric_branch p with ⟨h3,_,p⟩ | ⟨h3,_,p⟩
      · ow at p
        pnorm [r2, Nat.add_comm 64 ptr] at p
        onorm at h3
        obtain ⟨_,_,e,p⟩ := enter (k := 159) (by decide) rfl p
        have sc3 := ((((sc1'.extend (ptr+32) 32).extend ptr 32).extend (ptr+64) 32).extend (ptr+64) 32)
        obtain ⟨a3,m3,g3,sa3,sc4,rfl⟩ := plainRun fork sc3.wf e
        clear e
        have sc5 := sc3.trans sc4
        have at5 := at_.scratch sc5
        have s0 : (m3.read (ptr+64) 32).1.toB256 = Nat.toB256 q.dependency := at5.dependency
        have s1 : (m3.read (ptr+96) 32).1.toB256 = Nat.toB256 q.dependencyRuntime := at5.dependencyRuntime
        simp only [plain_state (sa2.trans sa1)] at p
        ow at p
        obrto p with h4
        · ow at p
          pnorm [s0, s1, mask160, dm, Nat.add_comm 64 ptr, Nat.add_comm 96 ptr] at p
          obtain ⟨_,step,p⟩ := ric_next p
          obtain ⟨a4,_,sa4,rfl⟩ := hash_step step
          rw [extHash_state (sa3.trans (sa2.trans sa1))] at p
          ow at p
          rw [eqWord (extHash b (Nat.toB256 q.dependency).toAdr)] at p
          obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
          ow at p
          obtain ⟨gas,eq⟩ := ric_ret p
          onorm at h4 eq
          cases eq
          refine ⟨_,_,gas,sa4.trans (sa3.trans (sa2.trans sa1)),?_,St.congrStack ?_⟩
          · exact (sc5.extend _ _).extend _ _
          · simp only [List.set]
            congr 2
            apply flag_iff
            constructor
            · intro hd
              exact ⟨h1,h2,Or.inr ⟨h3,h4,hd⟩⟩
            · rintro ⟨_,_,⟨hz,_⟩|⟨_,_,hd⟩⟩
              · exact absurd hz h3
              · exact hd
        · ow at p
          obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
          ow at p
          obtain ⟨gas,eq⟩ := ric_ret p
          onorm at h4 eq
          cases eq
          refine ⟨_,_,gas,sa3.trans (sa2.trans sa1),?_,St.congrStack ?_⟩
          · exact sc5
          · simp only [List.set]
            rw [ite_eq_right h4, ite_eq_right ?_]
            rintro ⟨_,_,⟨hz,_⟩|⟨_,hp,_⟩⟩
            · exact h3 hz
            · exact h4 hp
      · ow at p
        pnorm [r3, Nat.add_comm 96 ptr] at p
        onorm at h3
        obtain ⟨gas,eq⟩ := ric_ret p
        cases eq
        refine ⟨_,_,gas,sa2.trans sa1,?_,St.congrStack ?_⟩
        · exact (((sc1'.extend _ _).extend _ _).extend _ _).extend _ _
        · simp only [List.set]
          congr 2
          apply flag_iff
          constructor
          · intro hd
            exact ⟨h1,h2,Or.inl ⟨h3,hd⟩⟩
          · rintro ⟨_,_,⟨_,hd⟩|⟨hn,_⟩⟩
            · exact hd
            · exact absurd h3 hn
    · ow at p
      onorm at h2
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      refine ⟨_,_,gas,sa2.trans sa1,?_,St.congrStack ?_⟩
      · exact (sc1'.extend _ _).extend _ _
      · simp only [List.set]
        rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2.1)]
  · ow at p
    onorm at h1 p
    obrto p with h2
    · onorm at h2
      exact absurd h2 h1
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    refine ⟨_,_,gas,sa1,sc1',St.congrStack ?_⟩
    simp only [List.set]
    rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]

open _root_.Lean _root_.Lean.Elab _root_.Lean.Elab.Tactic in
/-- `ow` that stops, instead of failing, at a node it cannot take (such as a
SWAP deeper than the stack). -/
elab "owu" " at " h:ident : tactic => do
  let mut i := 0
  while i < 100000 do
    let s ← saveState
    let ok ← try OwnerEvm.Walk.stepTac h catch _ => do s.restore; pure false
    unless ok do break
    i := i + 1

/-- The next node is a SWAP deeper than the stack: no run goes past it. -/
macro "under" " at " h:ident : tactic =>
  `(tactic| (obtain ⟨_, hd, _⟩ := ric_next $h
             have hs := Blanc.of_run_swap hd
             simp only [St.stack] at hs
             cases hs))

/-- `Profiles.present` on any pointer and any memory writes the two scratch
words only (the one-byte EXTCODECOPY of `_plain`). Discharges invoke's
`PresentScratch s`. -/
theorem presentScratch (fork : CoveredFork s.benvStat.fork) :
    ∀ (u a : Devm) (p : B256) (S : List B256) (m : Mem) (g : Nat),
      Mem.Wf m → SFunc.Run prog s (St u (p :: S) m g) t_3464_c194 (.returned a) →
      Scratch m a.memory := by
  intro u a x S m g wf run
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 159) (by decide) rfl p
  obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := plainRun fork (by mem_disch) e
  have sc1' := (Scratch.refl wf).read _ 32 |>.trans sc1
  clear e
  rcases S with _ | ⟨tag, S⟩
  · ow at p
    obrto p with h1
    · ow at p
      obtain ⟨_,step,p⟩ := ric_next p
      obtain ⟨a2,_,sa2,rfl⟩ := hash_step step
      ow at p
      obrto p with h2
      · ow at p
        rcases ric_branch p with ⟨h3,_,p⟩ | ⟨h3,_,p⟩
        · ow at p
          obtain ⟨_,_,e,p⟩ := enter (k := 159) (by decide) rfl p
          obtain ⟨a3,m3,g3,sa3,sc4,rfl⟩ :=
            plainRun fork ((((sc1'.read _ 32).read _ 32).read _ 32).read _ 32).wf e
          have sc5 := ((((sc1'.read _ 32).read _ 32).read _ 32).read _ 32).trans sc4
          clear e
          ow at p
          obrto p with h4
          · ow at p
            obtain ⟨_,step,p⟩ := ric_next p
            obtain ⟨a4,_,sa4,rfl⟩ := hash_step step
            ow at p
            obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
            owu at p
            under at p
          · ow at p
            obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
            owu at p
            under at p
        · owu at p
          under at p
      · owu at p
        under at p
    · ow at p
      obrto p with h2
      · exact absurd h2 h1
      owu at p
      under at p
  ow at p
  obrto p with h1
  · ow at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨a2,_,sa2,rfl⟩ := hash_step step
    ow at p
    obrto p with h2
    · ow at p
      rcases ric_branch p with ⟨h3,_,p⟩ | ⟨h3,_,p⟩
      · ow at p
        obtain ⟨_,_,e,p⟩ := enter (k := 159) (by decide) rfl p
        obtain ⟨a3,m3,g3,sa3,sc4,rfl⟩ :=
          plainRun fork ((((sc1'.read _ 32).read _ 32).read _ 32).read _ 32).wf e
        have sc5 := ((((sc1'.read _ 32).read _ 32).read _ 32).read _ 32).trans sc4
        clear e
        ow at p
        obrto p with h4
        · ow at p
          obtain ⟨_,step,p⟩ := ric_next p
          obtain ⟨a4,_,sa4,rfl⟩ := hash_step step
          ow at p
          obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
          ow at p
          obtain ⟨gas,eq⟩ := ric_ret p
          cases eq
          rw [St.memory]
          exact (sc5.read _ _).read _ _
        · ow at p
          obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
          ow at p
          obtain ⟨gas,eq⟩ := ric_ret p
          cases eq
          rw [St.memory]
          exact sc5
      · ow at p
        obtain ⟨gas,eq⟩ := ric_ret p
        cases eq
        rw [St.memory]
        exact (((sc1'.read _ _).read _ _).read _ _).read _ _
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      cases eq
      rw [St.memory]
      exact (sc1'.read _ _).read _ _
  · ow at p
    obrto p with h2
    · exact absurd h2 h1
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    rw [St.memory]
    exact sc1'

open Flat.Storage (builtinCode builtinCode_lt) in
/-- `FlatOwner._present(id, p)`: a built-in profile needs only its pinned
verifier's code hash; any other profile needs `Profiles.present(p)`. -/
def PresentFor (b : Devm) (id : Nat) (q : Flat.Storage.Profile) : Prop :=
  (builtinCode id ≠ 0 ∧ extHash b (Nat.toB256 q.dependency).toAdr = Nat.toB256 q.dependencyRuntime) ∨
  (builtinCode id = 0 ∧ ProfilePresent b q)

instance (b : Devm) (id : Nat) (q : Flat.Storage.Profile) : Decidable (PresentFor b id q) := by
  unfold PresentFor; infer_instance

theorem ProfilePresent.state {a : Devm} (h : a.state = b.state) (q : Flat.Storage.Profile) :
    ProfilePresent a q ↔ ProfilePresent b q := by
  unfold ProfilePresent
  simp only [extHash_state h, plain_state h]

theorem PresentFor.state {a : Devm} (h : a.state = b.state) (id : Nat) (q : Flat.Storage.Profile) :
    PresentFor a id q ↔ PresentFor b id q := by
  unfold PresentFor
  simp only [extHash_state h, ProfilePresent.state h]

open Flat.Storage (builtinCode builtinCode_lt) in
theorem presentIdRun {id ptr : Nat} {q : Flat.Storage.Profile} (fork : CoveredFork s.benvStat.fork)
    (hid : id < 2^256) (wf : Mem.Wf M) (at_ : ProfileAt M ptr q)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 id :: tag :: S) M G) t_1905_c131
      (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Scratch M m ∧
      d = St a (Nat.toB256 (if PresentFor b id q then 1 else 0) :: S) m g := by
  have hi := at_.hi
  have lo := at_.lo
  have db := at_.dependencyBound
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun e
  clear e
  rw [Nat.mod_eq_of_lt hid] at p
  have code := builtinCode_lt id
  ow at p
  onorm at p
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 194) (by decide) rfl p
    obtain ⟨a1,m1,g1,sa1,sc1,rfl⟩ := presentRun fork wf at_ e
    clear e
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h1
    simp only [mask8] at h1
    cases eq
    have z : builtinCode id = 0 := by omega
    refine ⟨_,_,gas,sa1,sc1,St.congrStack ?_⟩
    simp only [List.set]
    congr 2
    apply flag_iff
    unfold PresentFor
    constructor
    · intro h
      exact Or.inr ⟨z,h⟩
    · rintro (⟨nz,_⟩|⟨_,h⟩)
      · exact absurd z nz
      · exact h
  · ow at p
    have r2 : (M.read (ptr+64) 32).1.toB256 = Nat.toB256 q.dependency := at_.dependency
    have r3 : (M.read (ptr+96) 32).1.toB256 = Nat.toB256 q.dependencyRuntime := at_.dependencyRuntime
    pnorm [r2, r3, mask160, Nat.mod_eq_of_lt db, Nat.add_comm 64 ptr, Nat.add_comm 96 ptr] at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨a1,_,sa1,rfl⟩ := hash_step step
    ow at p
    rw [eqWord (extHash b (Nat.toB256 q.dependency).toAdr)] at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h1
    simp only [mask8] at h1
    cases eq
    have z : builtinCode id ≠ 0 := by omega
    refine ⟨_,_,gas,sa1,?_,St.congrStack ?_⟩
    · exact ((Scratch.refl wf).extend _ _).extend _ _
    · simp only [List.set]
      congr 2
      apply flag_iff
      unfold PresentFor
      constructor
      · intro h
        exact Or.inl ⟨z,h⟩
      · rintro (⟨_,h⟩|⟨nz,_⟩)
        · exact h
        · exact absurd nz z

end Blanc.Lift.FlatSafeOwner
