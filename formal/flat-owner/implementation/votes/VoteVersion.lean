import FlatV.VoteNonceRuns
import FlatV.VoteArgs
import FlatV.SignVersion

/-! The Safe version gate of the legacy overload (`_safeFrom14`, entry 184),
forward: the caller answers `VERSION()` within its allowance with one short
ABI string that the gate accepts. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option hygiene false in
/-- The gate's flag is set: the length is below 33 and no old prefix matches. -/
macro "gatefin" : tactic => `(tactic| (
  obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hold
  simp only [n1, n2, n3, n4, n5, h1, ↓reduceIte] at hv
  all_goals first | (revert hv; decide) | (onorm at hv) | (simp at hv)))

/-- The caller is an ordinary account that answers `VERSION()` at the current
state, within 100,000 gas, with 96 bytes that `Flat.Safe.Version.from14`
accepts (Safe 1.4 or later). -/
structure VersionAnswer (s : Sevm) (b : Devm) : Prop where
  depth : s.depth ≠ 0
  plain : getDelegatedCodeAddress (b.state.getCode s.caller) = none
  regular : s.benvStat.rules.isPrecomp s.caller = false
  answer : ∃ out V, V ≤ 100000 ∧ out.length = 96 ∧
    Flat.Safe.Version.from14 (Sign.versionAnswer out) = true ∧
    RunsAt s b.state s.caller Sign.versionSelector out V

theorem VersionAnswer.same {u : Devm} (ok : VersionAnswer s b) (st : u.state = b.state) : VersionAnswer s u :=
  ⟨ok.depth, by rw [st]; exact ok.plain, ok.regular, by rw [st]; exact ok.answer⟩

/-- The return of `_safeFrom14`: a nonzero word, storage kept, code kept,
the free pointer still 128, memory grown below `L`, no gas gained. -/
abbrev RetGate (L c : Nat) (b : Devm) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' v m g, o = .returned (St b' (v :: S) m g) ∧ v ≠ 0 ∧ b'.getStor = b.getStor ∧ Sign.CodeKept b b' ∧
    After L M m ∧ FlatSafeOwner.mword m 64 = Nat.toB256 128 ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c ∧ g ≤ G

theorem RetGate.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : RetGate L c b M S G o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

/-- The selector word's first four bytes. -/
theorem selector_bytes {m : Mem} {w : B256} (h : FlatSafeOwner.mword m 128 = w)
    (hw : w.toBytes.take 4 = Sign.versionSelector) : (m.read 128 4).1 = Sign.versionSelector := by
  have sp := read_split m 128 4 28
  simp only [Nat.reduceAdd] at sp
  rw [read_word, h] at sp
  have l4 : (m.read 128 4).1.length = 4 := by rw [read_fst, sliceD_length]
  rw [← hw, sp, List.take_left' l4]

/-- A word of the copied-back answer. -/
theorem answer_word {Mw : Mem} {out : Bytes} (wf : Mem.Wf Mw) (hlen : out.length = 96) {i : Nat}
    (hi : i + 32 ≤ 96) :
    FlatSafeOwner.mword ((Mw.extends [(128, 4), (128, 96)]).write 128 out) (128 + i) =
      Nat.toB256 (Sign.answerWord out i) := by
  unfold FlatSafeOwner.mword Sign.answerWord
  rw [read_write_in (by mem_disch) (by omega) (by omega), Nat.add_sub_cancel_left]
  exact (toB256_toNat _).symm

/-- The gate's accepted answer, as plain facts on its three words. -/
theorem answer_facts {out : Bytes} (yes : Flat.Safe.Version.from14 (Sign.versionAnswer out) = true) :
    Sign.answerWord out 0 = 32 ∧ Sign.answerWord out 32 < 33 ∧
      Flat.Safe.Version.old (Sign.answerWord out 64 / 2^224) = false := by
  unfold Flat.Safe.Version.from14 Sign.versionAnswer at yes
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at yes
  exact ⟨yes.1.1.2, yes.1.2, yes.2⟩

/-- `_safeFrom14` (entry 184), forward: on the start memory (free pointer 128,
at most 128 bytes) the caller's accepted `VERSION()` answer gives a nonzero
word; storage is kept, nonempty code is kept, memory grows to 224 bytes. -/
theorem gate (fork : CoveredFork s.benvStat.fork) (ok : VersionAnswer s b)
    (wf : Mem.Wf M) (fp : FlatSafeOwner.mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0)
    (big : 96 ≤ M.size) (small : M.size ≤ 128) (room : S.length ≤ 1000)
    (gas : 110000 ≤ G) (bound : G < 2^256) :
    Reaches prog s (St b (tag :: S) M G) t_1c7b_c184 (RetGate 224 104000 b M S G) := by
  obtain ⟨out, V, hV, hlen, yes, runs⟩ := ok.answer
  obtain ⟨h0, h1, hold⟩ := answer_facts yes
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  obtain ⟨L, eL⟩ : ∃ L, L = 224 := ⟨_, rfl⟩
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have cL : calculateMemoryGasCost L = 21 := by rw [eL]; decide
  have c160 : calculateMemoryGasCost 160 = 15 := by decide
  have c224 : calculateMemoryGasCost 224 = 21 := by decide
  have c0 : calculateMemoryGasCost M.size ≤ 12 := by
    have := calc_mono small
    have h128 : calculateMemoryGasCost 128 = 12 := by decide
    omega
  unfold t_1c7b_c184
  fpay 23
  swalk 2
  rdfp
  swalk 2
  wrt 128
  have s160 : Mw.size = 160 := by
    rw [Nat.max_def] at top
    split_ifs at top <;> omega
  fpay 31
  swalk 6
  refine Reaches.back (fun _ h => rx_caller (by wroom) h) ?_
  swalk 1
  have hx : (Mw.extends [(128, 4), (128, 96)]).size = 224 := by
    show memExtsSize Mw.size [(128, 4), (128, 96)] = 224
    rw [s160]
    decide
  refine Reaches.staticcallGrow (i := 128) (w := 4) (o := 128) (z := 96) (n := 224) (V := V) (out := out)
    fork ok.depth (by wroom) (by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)])
    rfl rfl rfl rfl
    hx (by omega) (by rw [toAdr_toB256]; exact ok.plain) (by rw [toAdr_toB256]; exact ok.regular)
    (by rw [toAdr_toB256, selector_bytes vk (by decide +kernel)]; exact runs)
    (by omega) fun d st code hrd cost less => ?_
  rw [List.take_of_length_le (by omega : out.length ≤ 96)]
  have size2 : ((Mw.extends [(128, 4), (128, 96)]).write 128 out).size = 224 :=
    (Mem.size_write_of_size hx (by decide) hlen).trans (memExtSize_of_le (by decide) (by decide))
  have wf2 : Mem.Wf ((Mw.extends [(128, 4), (128, 96)]).write 128 out) := by mem_disch
  have fp2 : FlatSafeOwner.mword ((Mw.extends [(128, 4), (128, 96)]).write 128 out) 64 = Nat.toB256 128 := by
    rw [← fp]
    unfold FlatSafeOwner.mword
    mem_simp
  have w0 : FlatSafeOwner.mword ((Mw.extends [(128, 4), (128, 96)]).write 128 out) 128 =
      Nat.toB256 (Sign.answerWord out 0) := answer_word (i := 0) wf hlen (by omega)
  have w1 : FlatSafeOwner.mword ((Mw.extends [(128, 4), (128, 96)]).write 128 out) 160 =
      Nat.toB256 (Sign.answerWord out 32) := answer_word (i := 32) wf hlen (by omega)
  have w2 : FlatSafeOwner.mword ((Mw.extends [(128, 4), (128, 96)]).write 128 out) 192 =
      Nat.toB256 (Sign.answerWord out 64) := answer_word (i := 64) wf hlen (by omega)
  generalize (Mw.extends [(128, 4), (128, 96)]).write 128 out = m2 at size2 wf2 fp2 w0 w1 w2 ⊢
  have al2 : m2.size % 32 = 0 := by omega
  clear al
  have al := al2
  have lt64 : Sign.answerWord out 64 < 2^256 := B256.toNat_lt _
  have lt32 : Sign.answerWord out 32 < 2^256 := B256.toNat_lt _
  fpay 40
  swalk 7
  refine Reaches.branchTo_cases (g := t_1d00_c31) rfl (fun _ => ?_) (fun h => ?_)
  rotate_left
  · exfalso
    rw [hrd, hlen] at h
    revert h
    decide
  try unfold t_1cb8_c184
  fpay 166
  swalk 3
  rd (192)
  rw [w2]
  swalk 32
  rd (160)
  rw [w1]
  swalk 3
  rd (128)
  rw [w0, h0]
  swalk 7
  try unfold t_1d00_c31
  swalk 4
  refine Reaches.ret ⟨_, _, _, _, rfl, ?_, st, code,
    After.of wf2 al (by omega) fp2 (by omega) (by omega) (by omega) (by omega : 224 ≤ 2^32), fp2, by omega,
    by omega⟩
  intro hv
  unfold Flat.Safe.Version.old at hold
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Nat.reducePow] at hold
  onorm at hv
  gatefin

end Blanc.Lift.FlatSafeOwner.Live.Vote
