import FlatV.CatalogDigest
import FlatV.ConfigWrite
import FlatV.LiveActive

/-! `_keep(id, p)` forward (entry 118): nothing for a built-in ID, otherwise
the six profile words. The storage it leaves is `Config.writeProfile`'s on the
constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A return with the arguments popped that changed only the scratch words:
same size, words from 64 on unchanged, at most `c` spent. -/
abbrev Scr0 (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ m.size = M.size ∧ Scratch M m ∧ G ≤ g + c

theorem Scr0.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Scr0 M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `_keep(id, p)` for the memory profile at `p`. -/
theorem storeProfile {id fv : B256} {p L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hstatic : s.isStatic = false) (hML : M.size = L) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = fv) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (hp : p + 192 ≤ M.size) (room : S.length ≤ 990) (gas : 160000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 p :: id :: tag :: S) M G) t_194f_c118 (Scr0 M S G 160000) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM : M.size ≤ L := hML.le
  have hL : L % 32 = 0 := hML ▸ al
  have hcm := calc_mono hM
  have hcl : calculateMemoryGasCost M.size = calculateMemoryGasCost L := by rw [hML]
  have same : ∀ j, 64 ≤ j → mword M j = mword M j := fun _ _ => rfl
  unfold t_194f_c118
  fpay 28
  fwalk 4
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega)) Leaf1.ret
    fun D q _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := q
  cases e1
  try unfold t_1958_c118
  fpay 35
  fwalk 6
  refine Reaches.branchTo_cases (g := t_16ae_c28) rfl (fun _ => ?_) (fun _ => ?_)
  · try unfold t_1962_c118
    fpay 18
    fwalk 3
    wrs (0)
    fpay 22
    fwalk 4
    wrs (32)
    fpay 73
    fwalk 4
    kc (0) 64 42
    fwalk 1
    rd (p)
    fwalk 1
    sl
    fpay 40
    fwalk 10
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 31
    fwalk 3
    rd (p + 32)
    fwalk 3
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 34
    fwalk 3
    rd (p + 64)
    fwalk 4
    sl
    fpay 40
    fwalk 10
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 31
    fwalk 3
    rd (p + 96)
    fwalk 3
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 31
    fwalk 3
    rd (p + 128)
    fwalk 3
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 34
    fwalk 2
    rd (p + 160)
    fwalk 5
    sl
    fpay 40
    fwalk 10
    refine Reaches.sstore fork hstatic (by omega) fun _ _ _ => ?_
    fpay 18
    exact Reaches.ret ⟨_, _, _, rfl, by omega, ⟨wf, same⟩, by omega⟩
  · try unfold t_16ae_c28
    fpay 23
    fwalk 3
    exact Reaches.ret ⟨_, _, _, rfl, rfl, ⟨wf, same⟩, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
