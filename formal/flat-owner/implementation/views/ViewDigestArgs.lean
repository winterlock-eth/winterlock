import FlatV.ViewRead
import FlatV.LiveDecode

/-! The argument decoders of `retireDigest` (entry 104) and
`configureDigest` (84), forward, and the result shapes shared with the
decoders of `resetDigest` (96, in ViewGrant) and `editDigest` (79, in
ViewDigest). Each checks the calldata length and the width of every
argument; the words come from the backward lemmas of the argument checks on
the constructed runs. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Three decoded words (the first argument deepest); memory unchanged, state kept. -/
abbrev Args3 (b : Devm) (M : Mem) (S : List B256) (G c x y z : Nat) (o : Outcome) : Prop :=
  ∃ b' g, o = .returned (St b' (Nat.toB256 z :: Nat.toB256 y :: Nat.toB256 x :: S) M g) ∧
    b'.state = b.state ∧ G ≤ g + c

theorem Args3.ret {c x y z : Nat} (o : Outcome) (h : Args3 b M S G c x y z o) : ∃ D, o = .returned D :=
  let ⟨_, _, e, _⟩ := h; ⟨_, e⟩

/-- Four decoded words (the first argument deepest). -/
abbrev Args4 (b : Devm) (M : Mem) (S : List B256) (G c x y z w : Nat) (o : Outcome) : Prop :=
  ∃ b' g, o = .returned (St b' (Nat.toB256 w :: Nat.toB256 z :: Nat.toB256 y :: Nat.toB256 x :: S) M g) ∧
    b'.state = b.state ∧ G ≤ g + c

theorem Args4.ret {c x y z w : Nat} (o : Outcome) (h : Args4 b M S G c x y z w o) :
    ∃ D, o = .returned D :=
  let ⟨_, _, e, _⟩ := h; ⟨_, e⟩

/-- Five decoded words (the first argument deepest). -/
abbrev Args5 (b : Devm) (M : Mem) (S : List B256) (G c x y z w v : Nat) (o : Outcome) : Prop :=
  ∃ b' g, o = .returned (St b' (Nat.toB256 v :: Nat.toB256 w :: Nat.toB256 z :: Nat.toB256 y ::
    Nat.toB256 x :: S) M g) ∧ b'.state = b.state ∧ G ≤ g + c

theorem Args5.ret {c x y z w v : Nat} (o : Outcome) (h : Args5 b M S G c x y z w v o) :
    ∃ D, o = .returned D :=
  let ⟨_, _, e, _⟩ := h; ⟨_, e⟩

/-- `retireDigest(uint128,uint64,uint64)` (entry 104). -/
theorem retireArgs (fork : CoveredFork s.benvStat.fork)
    (lo : 100 ≤ s.data.length) (hi : s.data.length < 2^255) (w4 : cdw s 4 < 2^128)
    (w36 : cdw s 36 < 2^64) (w68 : cdw s 68 < 2^64) (room : S.length ≤ 990) (gas : 1000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3fd6_c104
      (Args3 b M S G 1000 (cdw s 4) (cdw s 36) (cdw s 68)) := by
  have push := fork.rules_push0
  unfold t_3fd6_c104
  fpay 50
  cwalk 11
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3fe8_c104
  fpay 30
  cwalk 4
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) w4 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg128 (off := 4) run
  have hx1 := (List.cons.inj (St.stack_inj e2)).1
  have hs1 := St.state_inj e2
  rw [show (4:Nat) % 2^256 = 4 by norm_num] at hx1
  subst hx1
  clear e2 run
  try unfold t_3ff1_c104
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 36) (by decide) w36 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg64 (off := 36) run
  have hx2 := (List.cons.inj (St.stack_inj e2)).1
  have hs2 := St.state_inj e2
  rw [show (36:Nat) % 2^256 = 36 by norm_num] at hx2
  subst hx2
  clear e2 run
  try unfold t_3fff_c104
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 68) (by decide) w68 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg64 (off := 68) run
  have hx3 := (List.cons.inj (St.stack_inj e2)).1
  have hs3 := St.state_inj e2
  rw [show (68:Nat) % 2^256 = 68 by norm_num] at hx3
  subst hx3
  clear e2 run
  try unfold t_400d_c104
  fpay 40
  cwalk 8
  try onorm
  exact Reaches.ret ⟨_, _, rfl, hs3.trans (hs2.trans hs1), by omega⟩

/-- A `bool` argument (entry 162). -/
theorem boolArg_fwd {a : Nat} (ha : a < 2^256) (w : cdw s a < 2) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3d2b_c162 (Leaf1 M S G 200) := by
  unfold t_3d2b_c162
  fpay 45
  cwalk 9
  refine Reaches.branchTo_cases (g := t_3c6a_c76) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_3c6a_c76
    fpay 27
    cwalk 4
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- `configureDigest(uint128,bytes32,bool,uint64)` (entry 84). -/
theorem configureArgs (fork : CoveredFork s.benvStat.fork)
    (lo : 132 ≤ s.data.length) (hi : s.data.length < 2^255) (w4 : cdw s 4 < 2^128)
    (w68 : cdw s 68 < 2) (w100 : cdw s 100 < 2^64) (room : S.length ≤ 990) (gas : 1000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_42bb_c84
      (Args4 b M S G 1000 (cdw s 4) (cdw s 36) (cdw s 68) (cdw s 100)) := by
  have push := fork.rules_push0
  unfold t_42bb_c84
  fpay 55
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_42ce_c84
  fpay 30
  cwalk 4
  try onorm
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) w4 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg128 (off := 4) run
  have hx1 := (List.cons.inj (St.stack_inj e2)).1
  have hs1 := St.state_inj e2
  rw [show (4:Nat) % 2^256 = 4 by norm_num] at hx1
  subst hx1
  clear e2 run
  try unfold t_42d7_c84
  fpay 60
  cwalk 14
  try onorm
  refine Reaches.callRet (j := 162) (g := t_3d2b_c162) rfl
    (boolArg_fwd (a := 68) (by decide) w68 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := argBool (off := 68) run
  have hx2 := (List.cons.inj (St.stack_inj e2)).1
  have hs2 := St.state_inj e2
  rw [show (68:Nat) % 2^256 = 68 by norm_num] at hx2
  subst hx2
  clear e2 run
  try unfold t_42ec_c84
  fpay 40
  cwalk 8
  try onorm
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 100) (by decide) w100 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg64 (off := 100) run
  have hx3 := (List.cons.inj (St.stack_inj e2)).1
  have hs3 := St.state_inj e2
  rw [show (100:Nat) % 2^256 = 100 by norm_num] at hx3
  subst hx3
  clear e2 run
  try unfold t_41a5_c84
  fpay 45
  cwalk 10
  try onorm
  exact Reaches.ret ⟨_, _, rfl, hs3.trans (hs2.trans hs1), by omega⟩

end Blanc.Lift.FlatSafeOwner.Views
