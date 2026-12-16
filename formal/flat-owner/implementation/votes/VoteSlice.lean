import FlatV.VoteArgs
import FlatV.SignSlice

/-! Small calldata helpers of the vote path, forward: a checked slice of a
calldata `bytes` (entry 147), a word load from a 32-byte slice (148), checked
addition (149) and subtraction (146). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Arithmetic side goals about word values. -/
macro "vnum" : tactic => `(tactic| first | omega | (onorm; done) | (simp only [toNat_toB256']; omega) | (onorm; omega) |
  (onorm; simp only [toNat_toB256']; omega) | decide | (simp only [toNat_toB256', Nat.reducePow]; omega))

/-- Word equalities between literal forms. -/
macro "vlit" : tactic => `(tactic| first | rfl | (onorm; done) | (onorm; rw [← toB256_mod]; congr 1; omega) |
  (apply B256.toNat_inj; simp only [B256.toNat_add, B256.toNat_sub, toNat_toB256', Nat.lo]; omega) |
  (onorm; apply B256.toNat_inj; simp only [B256.toNat_add, B256.toNat_sub, toNat_toB256', Nat.lo]; omega) |
  (onorm; apply B256.toNat_inj; simp only [toNat_toB256', Nat.lo]; omega))

theorem sub_lit {a c : Nat} (lo : c ≤ a) (hi : a < 2^256) :
    Nat.toB256 a - Nat.toB256 c = Nat.toB256 (a - c) := by
  vlit

theorem add_lit {a c : Nat} (_hi : a + c < 2^256) :
    Nat.toB256 a + Nat.toB256 c = Nat.toB256 (a + c) := by
  vlit

/-- The top word of a returned stack, from the backward pin. -/
theorem pin1 {b' b0 : Devm} {x v : B256} {S S' : List B256} {M M' : Mem} {g g' : Nat}
    (h : St b' (x :: S) M g = St b0 (v :: S') M' g') : x = v := (List.cons.inj (St.stack_inj h)).1

/-- The two top words of a returned stack, from the backward pin. -/
theorem pin2 {b' b0 : Devm} {x y v w : B256} {S S' : List B256} {M M' : Mem} {g g' : Nat}
    (h : St b' (x :: y :: S) M g = St b0 (v :: w :: S') M' g') : x = v ∧ y = w := by
  have e := St.stack_inj h
  simp only [List.cons.injEq] at e
  exact ⟨e.1, e.2.1⟩

theorem gtCheck_zero {a z : B256} (h : a.toNat ≤ z.toNat) : (a >? z) = 0 := by
  simp only [B256.gtCheck]
  rw [ite_eq_right_iff]
  intro gt
  exact absurd (B256.lt_iff_toNat_lt_toNat.mp gt) (by omega)

theorem ltCheck_zero {a z : B256} (h : z.toNat ≤ a.toNat) : (a <? z) = 0 := by
  simp only [B256.ltCheck]
  rw [ite_eq_right_iff]
  intro lt
  exact absurd (B256.lt_iff_toNat_lt_toNat.mp lt) (by omega)

/-- `bytes[a:z]` of a calldata slice (entry 147). -/
theorem slice147 {ptr len a z : B256} (fork : CoveredFork s.benvStat.fork) (h1 : a.toNat ≤ z.toNat)
    (h2 : z.toNat ≤ len.toNat) (room : S.length ≤ 1000) (gas : 300 ≤ G) :
    Reaches prog s (St b (ptr :: len :: a :: z :: tag :: S) M G) t_47eb_c147 (Leaf2B M S G 300) := by
  have push := fork.rules_push0
  unfold t_47eb_c147
  fpay 40
  swalk 8
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero h1] at h
    revert h
    decide
  try unfold t_47f9_c147
  fpay 36
  swalk 6
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero h2] at h
    revert h
    decide
  try unfold t_4805_c147
  fpay 49
  swalk 12
  exact Reaches.ret ⟨_, _, _, _, rfl, by omega, by omega⟩

/-- `bytes32(slice)` of a 32-byte calldata slice (entry 148). -/
theorem load148 {ptr : B256} (fork : CoveredFork s.benvStat.fork) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (ptr :: Nat.toB256 32 :: tag :: S) M G) t_4812_c148 (Leaf1B M S G 200) := by
  have push := fork.rules_push0
  unfold t_4812_c148
  fpay 42
  cwalk 8
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

/-- Checked `x + y` (entry 149). -/
theorem add149 {x y : B256} (fork : CoveredFork s.benvStat.fork) (h : x.toNat + y.toNat < 2^256)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (x :: y :: tag :: S) M G) t_484e_c149 (Leaf1B M S G 200) := by
  have push := fork.rules_push0
  unfold t_484e_c149
  fpay 45
  swalk 9
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h' => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero] at h'
    · revert h'
      decide
    · rw [B256.toNat_add]
      simp only [Nat.lo]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

/-- Checked `x - y` (entry 146). -/
theorem sub146 {x y : B256} (fork : CoveredFork s.benvStat.fork) (h : y.toNat ≤ x.toNat)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (x :: y :: tag :: S) M G) t_4ab9_c146 (Leaf1B M S G 200) := by
  have push := fork.rules_push0
  unfold t_4ab9_c146
  fpay 45
  swalk 9
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h' => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero] at h'
    · revert h'
      decide
    · rw [B256.toNat_sub, Nat.lo]
      omega
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
