import FlatV.RetireCalls
import FlatV.RetireHash
import OwnerEvm.ReturnWord
import FlatV.Layout

/-! Small read-only helpers on the row path: `era()`, `_genesisRow`, `_current`,
`Profiles.builtin` and `Profiles.builtinId`. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem mask64 (n : Nat) : 18446744073709551615 &&& n = n % 2^64 := by
  rw [Nat.and_comm, and_64]

theorem and128 (n : Nat) : n &&& 340282366920938463463374607431768211455 = n % 2^128 :=
  and_low_mask n 128

theorem mask128 (n : Nat) : 340282366920938463463374607431768211455 &&& n = n % 2^128 := by
  rw [Nat.and_comm, and128]

/-- Normalize the compiler's low masks. -/
macro "bits" : tactic => `(tactic| simp only [and_8, and_64, and128, mask8, mask64, mask128,
  Nat.reducePow] at *)

theorem loadState (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).state = b.state := by
  unfold afterSload
  split <;> rfl

theorem sto_state {a b : Devm} (h : a.state = b.state) : sto a = sto b := by
  funext x k
  exact sto_of_stor (fun x => congrFun (fromState h) x) x k

theorem St.congrStack {a : Devm} {S S' : List B256} {M : Mem} {g : Nat} (h : S = S') :
    St a S M g = St a S' M g := by rw [h]

theorem flag_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then 1 else 0 : Nat) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

/-- A helper that writes only the two scratch words (bytes 0 to 63) keeps
every other word, including the free-memory pointer at 64. -/
structure Scratch (M m : Mem) : Prop where
  wf : Mem.Wf m
  same : ∀ i, 64 ≤ i → mword m i = mword M i

theorem Scratch.refl {M : Mem} (wf : Mem.Wf M) : Scratch M M := ⟨wf, fun _ _ => rfl⟩

theorem Scratch.trans {a b c : Mem} (h : Scratch a b) (k : Scratch b c) : Scratch a c :=
  ⟨k.wf, fun i lo => (k.same i lo).trans (h.same i lo)⟩

theorem Scratch.room {a b : Mem} {f n : Nat} (h : Scratch a b) (r : Room a f n) : Room b f n :=
  ⟨h.wf, by have := h.same 64 (le_refl _); unfold mword at this; rw [this]; exact r.free, r.low, r.high⟩

theorem Scratch.keeps {a b : Mem} {f : Nat} (h : Scratch a b) : Keeps a b f :=
  fun i lo _ => h.same i (by omega)

/-- Hashing a mapping slot in scratch memory. -/
theorem scratch_hash {M : Mem} (wf : Mem.Wf M) (x y : B256) :
    Scratch M (((M.write 0 x.toBytes).write 32 y.toBytes).read 0 64).2 := by
  refine ⟨by mem_disch, fun i lo => ?_⟩
  unfold mword
  mem_simp

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `era()`: `_era`, or 1 while it is zero. -/
def eraWord (w : Nat → Nat) : Nat := if w 0 % 2^64 = 0 then 1 else w 0 % 2^64

theorem eraWord_pos (w : Nat → Nat) : 0 < eraWord w ∧ eraWord w < 2^64 := by
  unfold eraWord
  split <;> omega

theorem eraRun (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_03e4_c112 (.returned d)) :
    ∃ a g, a.state = b.state ∧ d = St a (Nat.toB256 (eraWord (sto b s.currentTarget)) :: S) M g := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  have e := Nat.mod_lt (sto b s.currentTarget 0) (show 0 < 2^64 by decide)
  obrto p with h
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    rw [Nat.and_comm, and_64] at h
    cases eq
    have z : sto b s.currentTarget 0 % 2^64 = 0 := by omega
    refine ⟨afterSload s b (Nat.toB256 0),gas,loadState _ _ _,?_⟩
    rw [eraWord, ite_eq_left z]
    rfl
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    rw [Nat.and_comm, and_64] at h eq
    cases eq
    have z : ¬ sto b s.currentTarget 0 % 2^64 = 0 := by omega
    refine ⟨afterSload s b (Nat.toB256 0),gas,loadState _ _ _,?_⟩
    rw [eraWord, ite_eq_right z]
    rfl

/-- `_genesisRow(row, e)`: row 0 in era 1 while `_rootWritten` is clear. -/
def genesisFlag (w : Nat → Nat) (z e : Nat) : Prop :=
  z % 2^128 = 0 ∧ e % 2^64 = 1 ∧ w 0 / 2^128 % 256 = 0

instance (w : Nat → Nat) (z e : Nat) : Decidable (genesisFlag w z e) := by
  unfold genesisFlag; infer_instance

theorem genesisRowRun {e z : Nat} (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 e :: Nat.toB256 z :: tag :: S) M G) t_1de5_c174 (.returned d)) :
    ∃ a g, a.state = b.state ∧
      d = St a (Nat.toB256 (if genesisFlag (sto b s.currentTarget) z e then 1 else 0) :: S) M g := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  have w0 := sto_lt b s.currentTarget 0
  obrto p with h1
  · ow at p
    obrto p with h2
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨_,gas,loadState _ _ _,St.congrStack ?_⟩
      simp only [List.set]
      congr 2
      apply flag_iff
      unfold genesisFlag
      omega
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨_,gas,rfl,St.congrStack ?_⟩
      simp only [List.set]
      congr 2
      unfold genesisFlag
      repeat' split
      all_goals omega
  · ow at p
    obrto p with h3
    · exact absurd h3 h1
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h1 h3 eq
      bits
      cases eq
      refine ⟨_,gas,rfl,St.congrStack ?_⟩
      simp only [List.set]
      congr 2
      unfold genesisFlag
      repeat' split
      all_goals omega

theorem currentRun {t : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 t :: tag :: S) M G) t_16b2_c168 (.returned d)) :
    ∃ g, d = St b S M g ∧ s.benvStat.time.toNat ≤ t % 2^64 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_timestamp step
  ow at p
  obrto p with h1
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h1 eq
    bits
    cases eq
    refine ⟨gas,rfl,?_⟩
    have h := eqCheck_ne_zero h1
    rw [← toB256_toNat s.benvStat.time] at h
    have lt := B256.toNat_lt s.benvStat.time
    onorm at h
    simp only [Nat.reducePow] at lt
    omega

open Flat.Storage (builtinCode builtinId lsfId originalId d6Id) in
/-- `Profiles.builtin`: compares the ID with the three constants. -/
theorem builtinRun {p : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 p :: tag :: S) M G) t_2ee6_c138 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (builtinCode (p % 2^256)) :: S) M g := by
  have p' := run.cut
  ow at p'
  rcases ric_branch p' with ⟨h1,_,q⟩ | ⟨h1,_,q⟩
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at h1 eq
    cases eq
    refine ⟨gas,St.congrStack ?_⟩
    have e : p % 2^256 = lsfId := by unfold lsfId; omega
    simp only [Nat.reducePow] at e
    simp [builtinCode, e]
  ow at q
  rcases ric_branch q with ⟨h2,_,q⟩ | ⟨h2,_,q⟩
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at h1 h2 eq
    cases eq
    refine ⟨gas,St.congrStack ?_⟩
    have e : p % 2^256 = originalId := by unfold originalId; omega
    simp only [Nat.reducePow] at e
    simp [builtinCode, e, lsfId, originalId]
  ow at q
  rcases ric_branch q with ⟨h3,_,q⟩ | ⟨h3,_,q⟩
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at h1 h2 h3 eq
    cases eq
    refine ⟨gas,St.congrStack ?_⟩
    have e : p % 2^256 = d6Id := by unfold d6Id; omega
    simp only [Nat.reducePow] at e
    simp [builtinCode, e, lsfId, originalId, d6Id]
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at h1 h2 h3 eq
    cases eq
    refine ⟨gas,St.congrStack ?_⟩
    have e1 : p % 2^256 ≠ lsfId := by unfold lsfId; omega
    simp only [Nat.reducePow] at e1
    have e2 : p % 2^256 ≠ originalId := by unfold originalId; omega
    simp only [Nat.reducePow] at e2
    have e3 : p % 2^256 ≠ d6Id := by unfold d6Id; omega
    simp only [Nat.reducePow] at e3
    simp [builtinCode, e1, e2, e3]

open Flat.Storage (builtinCode builtinId lsfId originalId d6Id) in
/-- `Profiles.builtinId` on a stored one-byte code. -/
theorem builtinIdRun {c : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 c :: tag :: S) M G) t_37f6_c205 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (builtinId (c % 256)) :: S) M g := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨h1,_,q⟩ | ⟨h1,_,q⟩
  · ow at q
    rcases ric_branch q with ⟨h2,_,q⟩ | ⟨h2,_,q⟩
    · ow at q
      obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
      ow at q
      obtain ⟨gas,eq⟩ := ric_ret q
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨gas,St.congrStack ?_⟩
      have e1 : c % 256 ≠ 1 := by omega
      have e2 : c % 256 ≠ 2 := by omega
      simp [builtinId, e1, e2, d6Id]
    · ow at q
      obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
      ow at q
      obtain ⟨gas,eq⟩ := ric_ret q
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨gas,St.congrStack ?_⟩
      have e1 : c % 256 ≠ 1 := by omega
      have e2 : c % 256 = 2 := by omega
      simp [builtinId, e2, originalId]
  · ow at q
    obtain ⟨gas,eq⟩ := ric_ret q
    onorm at h1 eq
    bits
    cases eq
    refine ⟨gas,St.congrStack ?_⟩
    have e1 : c % 256 = 1 := by omega
    simp [builtinId, e1, lsfId]

/-- `_admitted(id)`: the status word's admission era equals `era()`, or the
genesis profile in era 1. -/
def admittedFlag (w : Nat → Nat) (id : Nat) : Prop :=
  w (mapSlot id 5) % 2^64 = eraWord w ∨ (eraWord w = 1 ∧ id = Flat.Storage.lsfId)

instance (w : Nat → Nat) (id : Nat) : Decidable (admittedFlag w id) := by
  unfold admittedFlag; infer_instance

theorem admittedRun {id : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256) (wf : Mem.Wf M)
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1899_c164 (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Scratch M m ∧
      d = St a (Nat.toB256 (if admittedFlag (sto b s.currentTarget) id then 1 else 0) :: S) m g := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 112) (by decide) rfl p
  obtain ⟨a,_,sa,rfl⟩ := eraRun fork e
  ow at p
  okec at p
  ow at p
  have mem := scratch_hash wf (Nat.toB256 id) (Nat.toB256 5)
  have st := sto_state sa
  onorm at p
  simp only [scratch, st] at p
  obrto p with h1
  · ow at p
    obrto p with h2
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨_,_,gas,(loadState _ _ _).trans sa,mem,St.congrStack ?_⟩
      simp only [List.set]
      congr 2
      apply flag_iff
      have := eraWord_pos (sto b s.currentTarget)
      unfold admittedFlag Flat.Storage.lsfId
      omega
    · ow at p
      obtain ⟨gas,eq⟩ := ric_ret p
      onorm at h1 h2 eq
      bits
      cases eq
      refine ⟨_,_,gas,(loadState _ _ _).trans sa,mem,St.congrStack ?_⟩
      simp only [List.set]
      congr 2
      have := eraWord_pos (sto b s.currentTarget)
      unfold admittedFlag
      repeat' split
      all_goals omega
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h1 eq
    bits
    cases eq
    refine ⟨_,_,gas,(loadState _ _ _).trans sa,mem,St.congrStack ?_⟩
    simp only [List.set]
    congr 2
    have := eraWord_pos (sto b s.currentTarget)
    unfold admittedFlag
    repeat' split
    all_goals omega

end Blanc.Lift.FlatSafeOwner
