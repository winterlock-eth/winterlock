import FlatV.UpdateWriteContext

/-! Forward walk of `_store(row, k, stamp, e, epoch)` (entry 202, joined at
entry 75): `Profiles.builtin(k.profile)` (138), the `Stored` struct at the free
pointer, the five words of `rows[row]` and, for row 0, `_rootWritten = true`
(slot 0). Both arms of `code == 0` and of `row == 0` are walked. The stored
words come from the backward lemma `Edit.storeRun` applied to the run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with the arguments popped and the free pointer at `q`. -/
abbrev Ret0F (L c : Nat) (M : Mem) (S : List B256) (G q : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ mword m 64 = Nat.toB256 q ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem Ret0F.ret {L c q : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret0F L c M S G q o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

set_option hygiene false in
/-- Entry 75 on (the join of `_store`): the five row words, then `_rootWritten`
for row 0. -/
macro "stail" : tactic => `(tactic| (
  fwalk 2
  wr (f + 288)
  fpay 27
  fwalk 6
  wr (0)
  fpay 22
  fwalk 4
  wr (32)
  fpay 70
  fwalk 3
  kc (0) 64 42
  fwalk 1
  rd (f)
  fwalk 1
  refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
  fpay 31
  fwalk 3
  rd (f + 32)
  fwalk 3
  refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
  fpay 31
  fwalk 2
  rd (f + 64)
  fwalk 4
  sl
  fpay 240
  fwalk 3
  rd (f + 96)
  fwalk 3
  rd (f + 128)
  fwalk 3
  rd (f + 160)
  fwalk 3
  rd (f + 192)
  fwalk 58
  refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
  fpay 34
  fwalk 3
  rd (f + 224)
  fwalk 4
  sl
  fpay 84
  fwalk 3
  rd (f + 256)
  fwalk 20
  refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
  fpay 46
  fwalk 4
  rd (f + 288)
  fwalk 7
  refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
  fpay 29
  fwalk 3
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_3be0_c75
    fpay 15
    fwalk 2
    sl
    fpay 25
    fwalk 5
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 30
    fwalk 6
    exact Reaches.ret ⟨_, _, _, rfl, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩
  · try unfold t_08dc_c75
    fpay 31
    fwalk 7
    exact Reaches.ret ⟨_, _, _, rfl, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩))

/-- `_store(row, k, stamp, e, epoch)` (entry 202) for any words and a key at
`ptr` below the free pointer: returns with the free pointer at `f + 320`. -/
theorem store_fwd {ep e st tg : B256} {ptr f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hstatic : s.isStatic = false) (lower : 128 ≤ ptr) (outside : ptr + 192 ≤ f) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 320 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 990)
    (gas : 145000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (ep :: e :: st :: Nat.toB256 ptr :: tg :: tag :: S) M G) t_3930_c202
      (Ret0F L 145000 M S G (f + 320)) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_3930_c202
  fpay 38
  fwalk 6
  rd (ptr)
  fwalk 1
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, _, e1, hg1⟩ := q
  cases e1
  try unfold t_393d_c202
  fpay 34
  fwalk 4
  rdfp
  fwalk 4
  wrfp (f + 320)
  fpay 28
  fwalk 4
  rd (ptr + 32)
  fwalk 1
  wr (f)
  fpay 22
  fwalk 4
  wr (f + 32)
  fpay 37
  fwalk 5
  rd (ptr + 64)
  fwalk 3
  wr (f + 64)
  fpay 37
  fwalk 5
  rd (ptr + 96)
  fwalk 3
  wr (f + 96)
  fpay 37
  fwalk 5
  rd (ptr + 128)
  fwalk 3
  wr (f + 128)
  fpay 37
  fwalk 5
  rd (ptr + 160)
  fwalk 3
  wr (f + 160)
  fpay 28
  fwalk 6
  wr (f + 192)
  fpay 28
  fwalk 6
  wr (f + 224)
  fpay 28
  fwalk 6
  wr (f + 256)
  fpay 43
  fwalk 8
  refine Reaches.branch_cases (fun _ => ?_) (fun _ => ?_)
  · try unfold t_39dd_c202
    fpay 27
    fwalk 2
    refine Reaches.jump (g := t_39e5_c75) rfl ?_
    try unfold t_39e5_c75
    stail
  · try unfold t_39e2_c202
    fpay 21
    fwalk 2
    rd (ptr)
    try unfold t_39e5_c75
    stail

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.store_fwd
