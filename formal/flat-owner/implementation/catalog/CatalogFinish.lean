import FlatV.CatalogAuthorize

/-! `configure`'s common tail (join 5), forward: `_manager(survivor)` (119)
on the storage after the branch's writes, then `emit Configured(id, enable)`
(join 6) and the return. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem finish {f L : Nat} {u : Devm} (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false)
    (shape : ConfigShape s) (gh : GenesisHashes s u) (mgr : Manager s u (Nat.toB256 (cdw s 292)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size + 768 ≤ L) (hf : f + 9216 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St u (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) M G) t_0635_c5
      (Ret0 L 72000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  have cl : gLog + gLogdata * 32 + gLogtopic * 2 = 1381 := by decide
  have hv := shape.survivor
  unfold bodyStack t_0635_c5
  fpay 28
  swalk 4
  refine Reaches.callRet (j := 119) (g := t_164d_c119) rfl
    (manager_fwd (L := L) fork hv gh mgr hLb wf fp al hL hM (by omega) lo (by omega) (by slen) (by omega)) Ret0.ret
    fun D r run => ?_
  obtain ⟨b1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨_, a1, mm1, gg1, fe1, sa1, eq1, room1, flo1, fhi1, keep1⟩ :=
    manager_check (n := 0) fork hv ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hm1 := St.memory_inj eq1
  rw [← hm1] at room1 keep1
  clear eq1
  unfold managerSpace at fhi1
  have fp1 : mword m1 64 = Nat.toB256 fe1 := room1.free
  have fin1 : fe1 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM := af1.cap
  have gr1 := af1.grow
  have hcm := calc_mono hM
  try unfold t_063e_c5
  fpay 41
  swalk 5
  rdfp
  swalk 5
  wr (fe1)
  fpay 46
  swalk 3
  refine Reaches.jump (g := t_0672_c6) rfl ?_
  try unfold t_0672_c6
  swalk 2
  rdfp
  swalk 4
  refine Reaches.log2P (i' := fe1) (sz' := 32) hstatic (by onorm)
    (by onorm; omega) al (by omega)
    (by omega) fun g7 eq7 => ?_
  fpay 30
  swalk 6
  exact Reaches.ret ⟨_, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
