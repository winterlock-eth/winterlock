import FlatV.ViewDigest
import FlatV.EnrollmentDecode

/-! The decoder of `approvalDigest(Vote)` (entry 102), forward: the length
check, a fresh six-word memory struct (entry 180) and the six fields, each
checked by its type (`uint128`, `address`, `bool`, `uint8`) or copied
(`bytes32`). The words come from the backward lemmas of the checks on the
constructed runs; the struct is kept as `WordsAt`. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The six calldata words of a `Vote`. -/
def voteWords (s : Sevm) : List Nat := [cdw s 4, cdw s 36, cdw s 68, cdw s 100, cdw s 132, cdw s 164]

/-- The allocation of a six-word memory struct (entry 180): the free pointer
moves from `f` to `f + 192`, nothing else changes. -/
theorem alloc6_fwd {f : Nat} (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (big : 96 ≤ M.size) (hf : f + 192 < 2^64)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (tag :: S) M G) t_3ecb_c180 (fun o => ∃ m g,
      o = .returned (St b (Nat.toB256 f :: S) m g) ∧ Mem.Wf m ∧ m.size = M.size ∧
      mword m 64 = Nat.toB256 (f + 192) ∧ (∀ j, 96 ≤ j → mword m j = mword M j) ∧ G ≤ g + 200) := by
  have push := fork.rules_push0
  have hM : M.size ≤ M.size := le_rfl
  unfold t_3ecb_c180
  fpay 63
  fwalk 2
  refine Reaches.mread (i' := 64) (n := _) (by onorm) rfl al (by omega) (by wroom) ?_
  rw [fp]
  fwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    onorm
    split_ifs <;> first | decide | omega
  try unfold t_3f13_c180
  fpay 14
  fwalk 2
  refine Reaches.mstoreP (i' := 64) (L := M.size) (by onorm) al al hM (by omega) (by omega) ?_
  intro Mw gw alw grow inn hMw pot hcmw wfk vk kk top
  have cg := calc_mono grow
  fpay 21
  fwalk 1
  refine Reaches.ret ⟨_, _, rfl, wfk wf, by omega, (vk wf).trans (by wv), fun j hj => kk wf j (by omega),
    by omega⟩

/-- The decoded vote: the struct's pointer `f`, the six words from `f`, the
free pointer at `f + 192`, the state kept. -/
abbrev VoteRet (L c : Nat) (B : Devm) (M : Mem) (S : List B256) (G f T : Nat) (s : Sevm) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' (Nat.toB256 f :: S) m g) ∧ b'.state = B.state ∧ After L M m ∧ m.size ≤ T ∧
    mword m 64 = Nat.toB256 (f + 192) ∧ WordsAt m f (voteWords s) ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem VoteRet.ret {L c f T : Nat} {B : Devm} (o : Outcome) (h : VoteRet L c B M S G f T s o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- `approvalDigest((uint128,address,bytes32,bool,bytes32,uint8))` (entry 102). -/
theorem approvalArgs {f L T : Nat} (fork : CoveredFork s.benvStat.fork)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255) (w4 : cdw s 4 < 2^128)
    (w36 : cdw s 36 < 2^160) (w100 : cdw s 100 < 2) (w164 : cdw s 164 < 2^8)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 192 ≤ L) (lo128 : 128 ≤ f) (big : 96 ≤ M.size)
    (hT : M.size ≤ T) (hfT : f + 255 ≤ T)
    (room : S.length ≤ 990)
    (gas : 3000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3f4c_c102
      (VoteRet L 3000 b M S G f T s) := by
  have push := fork.rules_push0
  have hcm0 := calc_mono hM
  unfold t_3f4c_c102
  fpay 50
  cwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3f5d_c102
  fpay 20
  fwalk 4
  refine Reaches.callRet (j := 180) (g := t_3ecb_c180) rfl
    (alloc6_fwd fork wf fp al big (by omega) (by slen) (by omega))
    (fun o h => by obtain ⟨_, _, e, _⟩ := h; exact ⟨_, e⟩) fun D r _ => ?_
  obtain ⟨m0, g0, e0, wf0, sz0, fp0, -, hg0⟩ := r
  cases e0
  have c0 : calculateMemoryGasCost m0.size = calculateMemoryGasCost M.size := by rw [sz0]
  have wf := wf0
  have fp := fp0
  have al : m0.size % 32 = 0 := by rw [sz0]; exact al
  have gr0 : M.size ≤ m0.size := by omega
  have hM : m0.size ≤ L := by omega
  have hcm := calc_mono hM
  have t0 : m0.size ≤ T := by omega
  clear wf0 fp0
  try unfold t_3f66_c102
  fpay 30
  fwalk 4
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
  try unfold t_3f6f_c102
  fpay 40
  fwalk 2
  wrt (f)
  have t1 : Mw.size ≤ T := by omega
  clear top
  have W : WordsAt Mw f [cdw s 4] := ⟨vk, trivial⟩
  fpay 30
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 181) (g := t_3f19_c181) rfl
    (arg160_fwd (a := 36) (by decide) w36 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg160 (a := 36) run
  have hx2 := (List.cons.inj (St.stack_inj e2)).1
  have hs2 := St.state_inj e2
  rw [show (36:Nat) % 2^256 = 36 by norm_num] at hx2
  subst hx2
  clear e2 run
  try unfold t_3f7d_c102
  fpay 90
  fwalk 4
  wrt (f + 32)
  have t2 : Mw.size ≤ T := by omega
  clear top
  wsnoc W (cdw s 36)
  fpay 30
  cwalk 8
  try onorm
  wrt (f + 64)
  have t3 : Mw.size ≤ T := by omega
  clear top
  wsnoc W (cdw s 68)
  fpay 30
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 162) (g := t_3d2b_c162) rfl
    (boolArg_fwd (a := 100) (by decide) w100 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := argBool (off := 100) run
  have hx3 := (List.cons.inj (St.stack_inj e2)).1
  have hs3 := St.state_inj e2
  rw [show (100:Nat) % 2^256 = 100 by norm_num] at hx3
  subst hx3
  clear e2 run
  try unfold t_3f98_c102
  fpay 90
  fwalk 4
  wrt (f + 96)
  have t4 : Mw.size ≤ T := by omega
  clear top
  wsnoc W (cdw s 100)
  fpay 30
  cwalk 7
  try onorm
  wrt (f + 128)
  have t5 : Mw.size ≤ T := by omega
  clear top
  wsnoc W (cdw s 132)
  fpay 30
  fwalk 5
  try onorm
  refine Reaches.callRet (j := 182) (g := t_3f3c_c182) rfl
    (arg8_fwd (a := 164) (by decide) w164 (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg8 (a := 164) run
  have hx4 := (List.cons.inj (St.stack_inj e2)).1
  have hs4 := St.state_inj e2
  rw [show (164:Nat) % 2^256 = 164 by norm_num] at hx4
  subst hx4
  clear e2 run
  try unfold t_3fb3_c102
  fpay 50
  fwalk 4
  wrt (f + 160)
  have t6 : Mw.size ≤ T := by omega
  clear top
  wsnoc W (cdw s 164)
  fpay 30
  fwalk 5
  exact Reaches.ret ⟨_, _, _, rfl, hs4.trans (hs3.trans (hs2.trans hs1)),
    After.of wf al (by omega) fp (by omega) (by omega) hM hLb, t6, fp, W, by omega⟩

end Blanc.Lift.FlatSafeOwner.Views
