import FlatV.LiveDecode
import FlatV.LiveBuiltin
import FlatV.LiveEntry
import FlatV.LiveDispatch
import FlatV.EditFront

/-! The calldata side of `edit`: the six-word `Key` head check (entry 161),
the top-level `bytes` reader (167), the ABI decoder (86) and the wrapper
(216) that decodes, runs the body (87) and stops. Each returns with memory
unchanged; values come from edit's backward lemmas on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The head check of the six-word calldata `Key` struct (entry 161). -/
theorem structSix_fwd {a n : Nat} (hn : n < 2^64) (fit : a + 192 ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3d1b_c161 (Leaf1 M S G 200) := by
  have push := fork.rules_push0
  unfold t_3d1b_c161
  fpay 44
  cwalk 9
  refine Reaches.branchTo_cases (g := t_0cf1_c15) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  · try unfold t_0cf1_c15
    fpay 29
    cwalk 5
    exact Reaches.ret ⟨_, _, _, rfl, by omega⟩

/-- The compiler's reader of a top-level `bytes` argument (entry 167) whose
length word and contents lie inside the calldata. -/
theorem bytes_fwd {a n : Nat} (hn : n < 2^64) (ha : a + 32 ≤ n) (len : cdw s a < 2^64)
    (fits : a + 32 + cdw s a ≤ n) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 1000) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 a :: Nat.toB256 n :: tag :: S) M G) t_3c6f_c167 (LeafS M S G 400) := by
  have push := fork.rules_push0
  have c1 := cdw_lt s a
  unfold t_3c6f_c167
  fpay 43
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3c7f_c167
  fpay 44
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3c96_c167
  fpay 62
  cwalk 15
  refine Reaches.branchTo_cases (g := t_3cad_c77) rfl (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_3cad_c77
  fpay 32
  cwalk 6
  exact Reaches.ret ⟨_, [_, _], _, rfl, by omega⟩

/-- Well-formed `edit(uint128,uint128,Key,Signed,bytes,uint128)` calldata: the
head words in range, the `Signed` grant with its deadline and proof, and the
possession bytes inside calldata shorter than 2^64 bytes. Trailing bytes are
allowed and the dynamic offsets need not be canonical. -/
structure EditShape (s : Sevm) : Prop where
  size : s.data.length < 2^64
  head : 356 ≤ s.data.length
  signer : cdw s 4 < 2^128
  target : cdw s 36 < 2^128
  grantOffset : cdw s 260 < 2^64
  possessionOffset : cdw s 292 < 2^64
  survivor : cdw s 324 < 2^128
  grant : Edit.grantPos s + 64 ≤ s.data.length
  deadline : cdw s (Edit.grantPos s) < 2^64
  proofOffset : Edit.grantPos s + cdw s (Edit.grantPos s + 32) + 32 ≤ s.data.length
  proofEnd : Edit.grantPos s + cdw s (Edit.grantPos s + 32) + 32 +
    cdw s (Edit.grantPos s + cdw s (Edit.grantPos s + 32)) ≤ s.data.length
  possession : Edit.sliceWord s 292 + 32 ≤ s.data.length
  possessionLen : cdw s (Edit.sliceWord s 292) < 2^64
  possessionEnd : Edit.sliceWord s 292 + 32 + cdw s (Edit.sliceWord s 292) ≤ s.data.length

/-- The words the decoder (entry 86) returns, top first. -/
def args (s : Sevm) : List B256 :=
  [Nat.toB256 (cdw s 324), Edit.sliceLen s 292, Edit.slicePtr s 292, Nat.toB256 (Edit.grantPos s),
    Nat.toB256 68, Nat.toB256 (cdw s 36), Nat.toB256 (cdw s 4)]

/-- `edit`'s ABI decoder (entry 86). -/
theorem decode (shape : EditShape s) (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 900) (gas : 6000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_42fa_c86
      (LeafS M S G 6000) := by
  have push := fork.rules_push0
  have hl := shape.size
  have hh := shape.head
  have hg := shape.grant
  have hgo := shape.grantOffset
  have hpo := shape.possessionOffset
  have hp := shape.possession
  unfold Edit.grantPos Edit.sliceWord at hg
  unfold Edit.sliceWord at hp
  unfold t_42fa_c86
  fpay 56
  cwalk 15
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4311_c86
  fpay 28
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) shape.signer (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  try unfold t_431a_c86
  fpay 39
  cwalk 8
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 36) (by decide) shape.target (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e2, _⟩ := r
  cases e2
  try unfold t_4328_c86
  fpay 42
  cwalk 9
  try onorm
  refine Reaches.callRet (j := 161) (g := t_3d1b_c161) rfl
    (structSix_fwd (a := 68) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e3, _⟩ := r
  cases e3
  try unfold t_4337_c86
  fpay 53
  cwalk 12
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4353_c86
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 166) (g := t_3d3a_c166) rfl
    (struct_fwd (a := 4 + cdw s 260) hl (by omega) fork (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e4, _⟩ := r
  cases e4
  try unfold t_435f_c86
  fpay 55
  cwalk 13
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_437c_c86
  fpay 37
  cwalk 7
  try onorm
  refine Reaches.callRet (j := 167) (g := t_3c6f_c167) rfl
    (bytes_fwd (a := 4 + cdw s 292) hl hp shape.possessionLen shape.possessionEnd fork (by slen) (by omega))
    LeafS.ret fun D r run => ?_
  obtain ⟨_, _, _, e5, _⟩ := r
  cases e5
  obtain ⟨g5, eq5⟩ := Edit.readBytes (field := 292) run
  clear run
  have hg5 := St.gas_inj eq5
  rw [eq5]
  try unfold t_4388_c86
  fpay 52
  cwalk 13
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 324) (by decide) shape.survivor (by slen) (by omega)) Leaf1.ret fun D r _ => ?_
  obtain ⟨_, _, _, e6, _⟩ := r
  cases e6
  try unfold t_439c_c86
  fpay 52
  cwalk 13
  exact Reaches.ret ⟨_, [_, _, _, _, _, _, _], _, rfl, by omega⟩

/-- Entry 216 (`edit`): the decoder (86), the body (87) from the decoded
words and the entry memory, `STOP`. -/
theorem front (fork : CoveredFork s.benvStat.fork) (shape : EditShape s) {c : Nat}
    (gas : c + 63000 ≤ G)
    (body : ∀ g, c + 55000 ≤ g → Reaches prog s (St b (args s ++ [Nat.toB256 0x0231, Nat.toB256 Edit.selector])
      startMem g) t_108a_c87 (Ret0 131072 c startMem [Nat.toB256 Edit.selector] g)) :
    Reaches prog s (St b [Nat.toB256 Edit.selector] startMem G) t_03d1_c216 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have dsz := shape.size
  have hsz := startSize
  simp only [args, List.cons_append, List.nil_append] at body
  unfold t_03d1_c216
  fpay 33
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 86) (g := t_42fa_c86) rfl (decode shape fork (by simp) (by omega)) LeafS.ret
    fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := Edit.arguments run
  have hg' := St.gas_inj eq1
  subst hg'
  rw [eq1]
  clear run eq1
  try unfold t_03df_c216
  fpay 22
  swalk 2
  refine Reaches.callRet (j := 87) (g := t_108a_c87) rfl (body _ (by omega)) Ret0.ret fun D r _ => ?_
  obtain ⟨b2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  have k5 : calculateMemoryGasCost 131072 ≤ 46000 := by decide
  try unfold t_0231_c216
  fpay 11
  swalk 1
  exact ⟨_, ⟨_, rfl⟩, rx_stop⟩

/-- An `edit` call whose body halts succeeds, and its result is unique. -/
theorem entry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (sel : cdw s 0 / 2^224 = Edit.selector) (shape : EditShape s) {c : Nat}
    (gas : c + 63300 ≤ b.gasLeft)
    (body : ∀ g, c + 55000 ≤ g → Reaches prog s (St b (args s ++ [Nat.toB256 0x0231, Nat.toB256 Edit.selector])
      startMem g) t_108a_c87 (Ret0 131072 c startMem [Nat.toB256 Edit.selector] g)) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  have hd := shape.head
  have dsz := shape.size
  obtain ⟨o, ⟨D, rfl⟩, run⟩ := front (G := b.gasLeft - (154 + 74)) fork shape (by omega) body
  exact succeeds (k := 216) (c := 154) (f := t_03d1_c216)
    image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) ⟨D, run⟩

end Blanc.Lift.FlatSafeOwner.Live.Update
