import FlatV.LiveSpent
import FlatV.LiveCode

/-! Forward steps over other accounts' code (size, hash, a one-byte copy to
word 0) and the shape of walks that use only the scratch words 0 and 32. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false

variable {fs : List SFunc} {sevm : Sevm} {b : Devm} {S : List B256} {M : Mem} {G : Nat} {f : SFunc}
  {P : Outcome → Prop}

/-- `EXTCODEHASH` at most a cold access. -/
theorem Reaches.extcodehash {x : B256} (fork : CoveredFork sevm.benvStat.fork) (hroom : S.length < 1024)
    (gas : 2600 ≤ G)
    (k : ∀ g, g ≤ G → G ≤ g + 2600 → Reaches fs sevm (St (temporalAccountAccessBase b x.toAdr)
      (extHash b x.toAdr :: S) M g) f P) :
    Reaches fs sevm (St b (x :: S) M G) (.next (.reg .extcodehash) f) P := by
  have le := access_le b x.toAdr
  refine Reaches.pay _ (le.trans gas) fun g eq => ?_
  exact Reaches.back (fun _ r => rx_extcodehash fork hroom r) (k g (by omega) (by omega))

/-- `EXTCODECOPY` of one byte to offset 0: memory keeps its size and every
word from 32 on. -/
theorem Reaches.extcopy1 {x di ci sz : B256} (fork : CoveredFork sevm.benvStat.fork) (hdi : di.toNat = 0)
    (hsz : sz.toNat = 1) (al : M.size % 32 = 0) (big : 32 ≤ M.size) (gas : 2603 ≤ G)
    (k : ∀ m g, m.size = M.size → (Mem.Wf M → Mem.Wf m) →
      (Mem.Wf M → ∀ j, 32 ≤ j → FlatSafeOwner.mword m j = FlatSafeOwner.mword M j) → g ≤ G → G ≤ g + 2603 →
      Reaches fs sevm (St (temporalAccountAccessBase b x.toAdr) S m g) f P) :
    Reaches fs sevm (St b (x :: di :: ci :: sz :: S) M G) (.next (.reg .extcodecopy) f) P := by
  have le := access_le b x.toAdr
  have cost : temporalAccountAccessCost b x.toAdr + gasCopy * ceilDiv sz.toNat 32 =
      temporalAccountAccessCost b x.toAdr + 3 := by
    rw [hsz]; rfl
  refine Reaches.pay (temporalAccountAccessCost b x.toAdr + 3) (by omega) fun g eq => ?_
  have hin : di.toNat + sz.toNat ≤ M.size := by omega
  refine Reaches.back (fun _ r => rx_extcodecopyC fork rfl al hin cost r) (k _ g ?_ ?_ ?_ (by omega) (by omega))
  · rw [Mem.size_write_of_size rfl al (bytesSliceD_length _ _ _ _), memExtSize_of_le al (by omega)]
  · exact fun wf => wf.write _ _
  · intro wf j hj
    unfold FlatSafeOwner.mword
    rw [read_write_disj wf (.inr (by rw [bytesSliceD_length]; omega))]

/-- A return with one more word that changed only the scratch words: same
size, words from 64 on unchanged, at most `c` spent. -/
abbrev Scr1 (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ m.size = M.size ∧ Scratch M m ∧ G ≤ g + c

theorem Scr1.from {M M' : Mem} {S : List B256} {G G' c c' : Nat} {o : Outcome} (h : Scr1 M' S G' c' o)
    (sz : M'.size = M.size) (sc : Scratch M M') (gas : G ≤ G' + (c - c')) (le : c' ≤ c) : Scr1 M S G c o := by
  obtain ⟨b', x, m, g, e, szm, scm, hg⟩ := h
  exact ⟨b', x, m, g, e, szm.trans sz, sc.trans scm, by omega⟩

/-- `After` across a scratch-only change. -/
theorem _root_.Blanc.Lift.Forward.After.scratch {L : Nat} {M m m' : Mem} (h : After L M m) (sz : m'.size = m.size) (sc : FlatSafeOwner.Scratch m m') :
    After L M m' := by
  have e := sc.same 64 (Nat.le_refl _)
  exact ⟨sc.wf, by rw [sz]; exact h.al, by rw [sz]; exact h.grow, by rw [e]; exact h.lo,
    by rw [e, sz]; exact h.fin, by rw [sz]; exact h.cap⟩

theorem Scr1.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Scr1 M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

end Blanc.Lift.FlatSafeOwner.Live

namespace Blanc.Lift.Forward

set_option hygiene false in
/-- `MSTORE` to a scratch word (0 or 32); carries `same` (words from 64 on). -/
macro "wrs " i:term:max : tactic => `(tactic| (
  wr $i
  have same := fun j (hj : 64 ≤ j) => (kk j (by omega)).trans (same j hj)))

/-- Stack room for a callee. -/
macro "slen" : tactic => `(tactic| first | omega | (simp only [List.length_cons, List.length_set]; omega))

set_option hygiene false in
/-- `EXTCODESIZE`, paid out of the gas left. -/
macro "xsize" : tactic => `(tactic|
  refine Reaches.extcodesize fork (by wroom) (by omega) fun _ _ _ => ?_)

set_option hygiene false in
/-- `EXTCODEHASH`, paid out of the gas left. -/
macro "xhash" : tactic => `(tactic|
  refine FlatSafeOwner.Live.Reaches.extcodehash fork (by wroom) (by omega) fun _ _ _ => ?_)

set_option hygiene false in
/-- Continue after a scratch-only callee: memory facts carry over. -/
macro "scr " q:ident : tactic => `(tactic| (
  obtain ⟨_, _, Ms, gs, es, szs, scs, hgs⟩ := $q
  cases es
  have fp := (scs.same 64 (Nat.le_refl _)).trans fp
  have wf := scs.wf
  have hcs := congrArg calculateMemoryGasCost szs
  have al : Ms.size % 32 = 0 := by rw [szs]; exact al
  have hM : Ms.size ≤ L := by rw [szs]; exact hM
  have hcm := calc_mono hM
  have sames := scs.same
  clear scs))

set_option hygiene false in
/-- `scr` inside a scratch-only walk: also composes `same`. -/
macro "scrs " q:ident : tactic => `(tactic| (
  scr $q
  have same := fun j (hj : 64 ≤ j) => (sames j hj).trans (same j hj)))

set_option hygiene false in
/-- Close a scratch-only walk. -/
macro "sret" : tactic => `(tactic|
  exact Reaches.ret ⟨_, _, _, _, rfl, by omega, ⟨wf, same⟩, by omega⟩)

end Blanc.Lift.Forward
