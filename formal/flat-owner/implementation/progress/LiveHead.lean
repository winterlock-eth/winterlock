import FlatV.LiveExt
import FlatV.LiveLeaf

/-! Forward walk of `_head(era, group)` (entry 172) when the head is not
era 1's computed genesis head (era 1 with group 0). -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Era 1 and group 0 on the walk contradict the premise. -/
theorem eg_contra {eN gN : Nat} (he : eN < 2^64) (hg : gN < 2^64) (ng : ¬ (eN = 1 ∧ gN = 0))
    (h1 : ((Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] &&& Nat.toB256 eN) =? Bytes.toB256 [1]) =? 0 = 0)
    (h2 : ((Nat.toB256 gN &&& Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255]) =? 0) =? 0 = 0) :
    False := by
  have e1 := congrArg B256.toNat (eqCheck_ne_zero (eqCheck_eq_zero h1))
  have e2 := congrArg B256.toNat (eqCheck_ne_zero (eqCheck_eq_zero h2))
  rw [lit_eq _ (by decide), lit_eq _ (by decide), and_eq, toNat_toB256', toNat_toB256'] at e1
  rw [lit_eq _ (by decide), and_eq, toNat_toB256'] at e2
  simp only [Bytes.toNat, Bytes.toNat.aux, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow,
    Nat.reduceMod] at e1 e2
  have m1 : eN % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = eN :=
    Nat.mod_eq_of_lt (by omega)
  have m2 : gN % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = gN :=
    Nat.mod_eq_of_lt (by omega)
  have z : B256.toNat 0 = 0 := rfl
  rw [m1, mask64] at e1
  rw [m2, Nat.land_comm, mask64] at e2
  exact ng ⟨by omega, by omega⟩

theorem headAny_fwd {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (he : eN < 2^64) (hg : gN < 2^64)
    (ng : ¬ (eN = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 1000)
    (gas : 8000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: Nat.toB256 eN :: tag :: S) M G) t_21b3_c172 (Ret1 L 8000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_21b3_c172
  fpay 35
  fwalk 3
  rdfp
  fwalk 5
  wrfp (f + 96)
  fpay 18
  fwalk 3
  wr (f)
  fpay 28
  fwalk 6
  wr (f + 32)
  fpay 25
  fwalk 5
  wr (f + 64)
  fpay 28
  fwalk 6
  wr (0)
  fpay 16
  fwalk 2
  wr (32)
  fpay 70
  fwalk 2
  kc (0) 64 42
  fwalk 4
  wr (0)
  fpay 13
  fwalk 1
  wr (32)
  fpay 79
  fwalk 3
  kc (0) 64 42
  fwalk 1
  rdfp
  fwalk 4
  wrfp (f + 192)
  fpay 13
  fwalk 1
  sl
  fpay 13
  fwalk 1
  wr (f + 96)
  fpay 22
  fwalk 4
  sl
  fpay 37
  fwalk 9
  wr (f + 128)
  fpay 45
  fwalk 11
  wr (f + 160)
  fpay 35
  fwalk 5
  refine Reaches.branchTo_cases (g := t_2237_c34) rfl (fun h1a => ?_) (fun h1b => ?_)
  · try unfold t_222a_c172
    fpay 44
    fwalk 5
    try unfold t_2237_c34
    fwalk 4
    refine Reaches.branchTo_cases (g := t_224f_c35) rfl (fun h2a => ?_) (fun h2b => ?_)
    · try unfold t_223e_c34
      fpay 53
      fwalk 4
      rd (f + 160)
      fwalk 3
      try unfold t_224f_c35
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h3a => ?_) (fun h3b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h4a => ?_) (fun h4b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h5a => ?_) (fun h5b => ?_)
          · exfalso
            exact eg_contra he hg ng h1a h2a
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h6a => ?_) (fun h6b => ?_)
          · exfalso
            exact eg_contra he hg ng h1a h2a
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h7a => ?_) (fun h7b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h8a => ?_) (fun h8b => ?_)
          · exfalso
            exact eg_contra he hg ng h1a h2a
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h9a => ?_) (fun h9b => ?_)
          · exfalso
            exact eg_contra he hg ng h1a h2a
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
    · try unfold t_224f_c35
      fpay 30
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h10a => ?_) (fun h10b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h11a => ?_) (fun h11b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h12a => ?_) (fun h12b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h13a => ?_) (fun h13b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h14a => ?_) (fun h14b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h15a => ?_) (fun h15b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h16a => ?_) (fun h16b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
  · try unfold t_2237_c34
    fpay 30
    fwalk 4
    refine Reaches.branchTo_cases (g := t_224f_c35) rfl (fun h17a => ?_) (fun h17b => ?_)
    · try unfold t_223e_c34
      fpay 53
      fwalk 4
      rd (f + 160)
      fwalk 3
      try unfold t_224f_c35
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h18a => ?_) (fun h18b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h19a => ?_) (fun h19b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h20a => ?_) (fun h20b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h21a => ?_) (fun h21b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h22a => ?_) (fun h22b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h23a => ?_) (fun h23b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h24a => ?_) (fun h24b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
    · try unfold t_224f_c35
      fpay 30
      fwalk 4
      refine Reaches.branchTo_cases (g := t_2267_c36) rfl (fun h25a => ?_) (fun h25b => ?_)
      · try unfold t_2256_c35
        fpay 53
        fwalk 4
        rd (f + 128)
        fwalk 3
        try unfold t_2267_c36
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h26a => ?_) (fun h26b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h27a => ?_) (fun h27b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h28a => ?_) (fun h28b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
      · try unfold t_2267_c36
        fpay 30
        fwalk 4
        refine Reaches.branchTo_cases (g := t_2289_c37) rfl (fun h29a => ?_) (fun h29b => ?_)
        · try unfold t_226e_c36
          fpay 14
          fwalk 2
          sl
          fpay 50
          fwalk 7
          try unfold t_2289_c37
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h30a => ?_) (fun h30b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1
        · try unfold t_2289_c37
          fpay 27
          fwalk 3
          refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h31a => ?_) (fun h31b => ?_)
          · exfalso
            contradiction
          · try unfold t_0a22_c11
            fpay 29
            fwalk 5
            ret1

/-- `headAny_fwd` for memory already holding the free pointer's word. -/
theorem head_fwd {eN gN f L : Nat} (fork : CoveredFork s.benvStat.fork) (he : eN < 2^64) (hg : gN < 2^64)
    (ng : ¬ (eN = 1 ∧ gN = 0)) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size) (room : S.length ≤ 1000)
    (gas : 8000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 gN :: Nat.toB256 eN :: tag :: S) M G) t_21b3_c172 (Ret1 L 8000 M S G) :=
  headAny_fwd (big := by omega) fork he hg ng hLb wf fp al hL hM hf lo room gas

end Blanc.Lift.FlatSafeOwner.Live
