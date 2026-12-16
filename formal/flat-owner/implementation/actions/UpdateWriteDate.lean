import FlatV.LiveGenesis
import FlatV.Registration

/-! Forward walk of `Registration.date(prior, stamp, at)` (entry 175): the
four words of the history hash at `f + 32`, the length at `f`, the free
pointer moved to `f + 160`, the `require(result != 0)`. The third word is
any word: `edit` passes the block's TIMESTAMP, `historyRoot` passes the
stored creation time. The returned word is the hash; the backward lemmas
`Edit.datedHash` / `Edit.historyDate` read it from the run as well. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Registration.date(prior, stamp, w)` (entry 175) returns the nonzero history hash, with the free
pointer at `f + 160` and the memory from 128 below `f` kept. -/
theorem date_fwd {w : B256} {prior stamp f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (nz : Edit.dateHash prior stamp w.toNat ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 990)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (w :: Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G) t_22a4_c175
      (RetV L 400 M S G (Edit.dateHash prior stamp w.toNat) (f + 160) f) := by
  have shifts := fork.rules_shifts
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have kp : Keeps M M f := fun _ _ _ => rfl
  unfold t_22a4_c175
  fpay 32
  fwalk 3
  rdfp
  fwalk 4
  wr (f + 32)
  kkeep kp M f
  have W : WordsAt Mw (f + 32) [0xec60bb6eccff9fe0720613e7b20a3c2f689f70b14f4dc69075e26e230ce1a2bd] :=
    ⟨vk.trans (by wv), trivial⟩
  fpay 25
  fwalk 5
  wr (f + 64)
  kkeep kp M f
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := prior)
    (by simpa using vk)
  fpay 25
  fwalk 5
  wr (f + 96)
  kkeep kp M f
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := stamp)
    (by simpa using vk)
  fpay 25
  fwalk 5
  wr (f + 128)
  kkeep kp M f
  replace W := (W.keep fun j _ h2 => kk j (by first | omega | (simp at h2; omega))).snoc (w := w.toNat)
    (by simpa using vk.trans (toB256_toNat _).symm)
  fpay 45
  fwalk 5
  rdfp
  fwalk 6
  wr (f)
  have v0 : mword Mw f = Nat.toB256 128 := vk.trans (by wv)
  wkeep W
  kkeep kp M f
  fpay 16
  fwalk 2
  wrfp (f + 160)
  carry v0 f
  wkeep W
  kkeep kp M f
  fpay 110
  fwalk 1
  rd (f)
  rw [v0]
  fwalk 3
  kc (f + 32) 128 54
  have hk := kec_wordsAt _ W
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reduceMul] at hk
  have e : Hk ([0xec60bb6eccff9fe0720613e7b20a3c2f689f70b14f4dc69075e26e230ce1a2bd, prior, stamp,
      w.toNat].flatMap (be 32)) = Edit.dateHash prior stamp w.toNat := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Edit.dateHash, List.append_assoc]
  rw [hk, e]
  fwalk 8
  refine Reaches.branchTo_cases (g := t_0460_c3) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    have hlt : Edit.dateHash prior stamp w.toNat < 2^256 := by
      unfold Edit.dateHash; rw [← Hk_mod]; exact Nat.mod_lt _ (by decide)
    onorm at h
    omega
  · try unfold t_0460_c3
    fpay 31
    fwalk 6
    exact Reaches.ret ⟨_, _, _, _, rfl, rfl, fp, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, kp,
      by omega⟩

/-- `date_fwd` for a third word given as a number below `2^256` (historyRoot's `_created`). -/
theorem dateAt_fwd {prior stamp at_ f L : Nat} (fork : CoveredFork s.benvStat.fork) (hat : at_ < 2^256)
    (nz : Edit.dateHash prior stamp at_ ≠ 0) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 160 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 990)
    (gas : 400 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 at_ :: Nat.toB256 stamp :: Nat.toB256 prior :: tag :: S) M G) t_22a4_c175
      (RetV L 400 M S G (Edit.dateHash prior stamp at_) (f + 160) f) := by
  have e : (Nat.toB256 at_).toNat = at_ := by rw [toNat_toB256']; exact Nat.mod_eq_of_lt hat
  have h := date_fwd (w := Nat.toB256 at_) (prior := prior) (stamp := stamp) (tag := tag) (b := b) fork
    (by rw [e]; exact nz) hLb wf fp al hL hM hf lo fin room gas
  rw [e] at h
  exact h

end Blanc.Lift.FlatSafeOwner.Live.Update

#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.date_fwd
#print axioms Blanc.Lift.FlatSafeOwner.Live.Update.dateAt_fwd
