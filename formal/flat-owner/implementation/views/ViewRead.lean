import FlatV.LiveEntry
import FlatV.LiveSpent
import FlatV.Select
import FlatV.RetireDecode

/-! Common parts of the getter proofs: a getter call whose walk ends in a
known return value is the unique execution and changes no storage; the
argument decoders of the one-argument getters; the shared word and Boolean
returns. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def Returns (out : Bytes) (o : Outcome) : Prop :=
  ∃ d, o = .halted d ∧ d.output = out

/-- Dispatch to a getter with a proved return value. Determinism rules out
a different outcome, and the selector class rules out all storage changes. -/
theorem readView {k cost sel : Nat} {f : SFunc} {out : Bytes}
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256)
    (selector : cdw s 0 / 2^224 = sel)
    (checked : route (Nat.toB256 sel) k 10 tree cost = true) (target : prog[k]? = some f)
    (view : sel ∉ Routes.mutableSelectors) (gas : cost+74 ≤ b.gasLeft)
    (tail : Reaches prog s (St b [Nat.toB256 sel] startMem (b.gasLeft - (cost+74))) f (Returns out)) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = out ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  obtain ⟨_,⟨d,rfl,output⟩,run⟩ := tail
  have full := dispatched fork value lo hi selector checked target run
  rw [Nat.add_assoc,Nat.sub_add_cancel gas,← St.self fresh.1 fresh.2] at full
  obtain ⟨ex⟩ := lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩
  exact ⟨d,⟨ex⟩,output,Routes.view_storage image fresh fork ex (by rw [selector]; exact view),
    fun _ e => Exec.result_unique e ex⟩

theorem returnBytes {i sz : B256} {p n m : Nat} {out : Bytes}
    (atPos : i.toNat = p) (len : sz.toNat = n) (size : M.size = m)
    (aligned : m%32=0) (inside : p+n ≤ m) (bytes : (M.read p n).1 = out) :
    Reaches prog s (St b (i :: sz :: S) M G) (.last .return_) (Returns out) := by
  refine ⟨_,⟨_,rfl,rfl⟩,rx_return ?_ ?_⟩
  · rw [St.extCost_eq size,atPos,len,memExtSize_of_le aligned inside,Nat.sub_self]
  rw [atPos,len]
  exact bytes

/-- Entry 81 (and its copies at other entries): return the buffer from the
free pointer `f` to the end pointer `e`. -/
theorem returnFrom {g : SFunc} {x : B256} {f e : Nat} {out : Bytes} (tail : g = t_01bb_c81)
    (hx : x = Nat.toB256 e) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (lo : 128 ≤ f) (le : f ≤ e) (hin : e ≤ M.size) (hM : M.size < 2^64) (room : S.length ≤ 1000)
    (gas : 20 ≤ G) (bytes : (M.read f (e - f)).1 = out) :
    Reaches prog s (St b (x :: S) M G) g (Returns out) := by
  subst tail hx
  unfold t_01bb_c81
  fpay 19
  fwalk 2
  rdfp
  fwalk 4
  refine returnBytes (p := f) (n := e - f) (by rw [toNat_toB256']; omega) ?_ rfl al (by omega) bytes
  rw [sub_eq, toNat_toB256']
  omega

/-- The return of one word shared by the one-word getters (`t_01cc_c…`),
then entry 81. -/
def wordTail : SFunc := (.dest (.next (.push [0x40] (by decide)) (.next (.reg .mload)
  (.next (.reg (.swap 0)) (.next (.reg (.dup 1)) (.next (.reg .mstore) (.next (.push [0x20] (by decide))
  (.next (.reg .add) (.next (.push [0x01, 0xbb] (by decide)) (.jump 81))))))))))

theorem returnWord {g : SFunc} {v : B256} {f L : Nat} (tail : g = wordTail) (fork : CoveredFork s.benvStat.fork)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 32 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 1000)
    (gas : 100 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (v :: S) M G) g (Returns v.toBytes) := by
  subst tail
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold wordTail
  fpay 20
  fwalk 2
  rdfp
  fwalk 2
  wr (f)
  fpay 20
  fwalk 3
  refine Reaches.jump (g := t_01bb_c81) rfl (returnFrom (f := f) (e := f + 32) rfl (by wv) fp al lo
    (by omega) (by omega) (by omega) (by slen) (by omega) ?_)
  rw [show f + 32 - f = 32 by omega, read_word, vk]

/-- The Boolean return shared by `active` and `retired`: the value is
normalised by two `ISZERO`s, then entry 81. -/
def boolTail : SFunc := (.dest (.next (.push [0x40] (by decide)) (.next (.reg .mload)
  (.next (.reg (.swap 0)) (.next (.reg .iszero) (.next (.reg .iszero) (.next (.reg (.dup 1))
  (.next (.reg .mstore) (.next (.push [0x20] (by decide)) (.next (.reg .add)
  (.next (.push [0x01, 0xbb] (by decide)) (.jump 81))))))))))))

def boolWord (v : Nat) : Bytes := toU8 (be 32 (if v ≠ 0 then 1 else 0))

theorem iszero2 {v : Nat} (small : v < 2^256) :
    B256.eqCheck (B256.eqCheck (Nat.toB256 v) 0) 0 = Nat.toB256 (if v ≠ 0 then 1 else 0) := by
  by_cases h : v = 0
  · subst h
    decide
  · have ne : Nat.toB256 v ≠ 0 := by
      rw [Ne, toB256_eq_zero_iff, Nat.mod_eq_of_lt small]
      exact h
    have z : B256.eqCheck (Nat.toB256 v) 0 = 0 := by
      unfold B256.eqCheck
      rw [ite_eq_right ne]
    rw [z]
    simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
    decide

/-- The two getters returning a Boolean. -/
theorem returnBool {g : SFunc} {x : B256} {v f L : Nat} (tail : g = boolTail) (hx : x = Nat.toB256 v)
    (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32) (small : v < 2^256)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hf : f + 32 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 1000)
    (gas : 100 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (x :: S) M G) g (Returns (boolWord v)) := by
  subst tail hx
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold boolTail
  fpay 25
  fwalk 2
  rdfp
  fwalk 4
  have e := iszero2 small
  wr (f)
  fpay 20
  fwalk 3
  refine Reaches.jump (g := t_01bb_c81) rfl (returnFrom (f := f) (e := f + 32) rfl (by wv) fp al lo
    (by omega) (by omega) (by omega) (by slen) (by omega) ?_)
  rw [show f + 32 - f = 32 by omega, read_word, vk]
  rw [e, toBytes_toB256]
  rfl

/-! A getter call starts with the free pointer (128) above the memory size
(96). A callee that returns before allocating leaves it there, so the
walks of such callees end in `RetW`: `Ret1` without the free pointer below
the memory size. -/

/-- Memory after a callee of a fresh call: well formed, word aligned, grown,
the free pointer at 128 or above, below the cap `L`. -/
structure Grown (L : Nat) (M m : Mem) : Prop where
  wf : Mem.Wf m
  al : m.size % 32 = 0
  grow : M.size ≤ m.size
  lo : 128 ≤ (mword m 64).toNat
  cap : m.size ≤ L

theorem Grown.of_after {L : Nat} {M m : Mem} (h : After L M m) : Grown L M m :=
  ⟨h.wf, h.al, h.grow, h.lo, h.cap⟩

theorem Grown.trans {L L' : Nat} {M M' m : Mem} (h : Grown L' M' m) (grow : M.size ≤ M'.size) (le : L' ≤ L) :
    Grown L M m :=
  ⟨h.wf, h.al, by have := h.grow; omega, h.lo, by have := h.cap; omega⟩

/-- A return with one more word, memory `Grown`, at most `c` spent out of the potential. -/
abbrev RetW (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ Grown L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

theorem RetW.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : RetW L c M S G o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩

theorem RetW.from {L L' c c' : Nat} {M M' : Mem} {S : List B256} {G G' : Nat} {o : Outcome}
    (h : RetW L' c' M' S G' o) (grow : M.size ≤ M'.size)
    (gas : G + calculateMemoryGasCost M.size ≤ G' + calculateMemoryGasCost M'.size + (c - c')) (le : c' ≤ c)
    (hL : L' ≤ L) : RetW L c M S G o := by
  obtain ⟨b', x, m, g, e, gr, gas'⟩ := h
  exact ⟨b', x, m, g, e, gr.trans grow hL, by omega⟩

theorem RetW.of_ret1 {L c : Nat} {M : Mem} {S : List B256} {G : Nat} {o : Outcome} (h : Ret1 L c M S G o) :
    RetW L c M S G o :=
  let ⟨b', x, m, g, e, af, gas⟩ := h
  ⟨b', x, m, g, e, Grown.of_after af, gas⟩

set_option hygiene false in
/-- Close a walk with one returned word, the memory facts named as in the walk macros. -/
macro "retw" : tactic => `(tactic|
  exact Reaches.ret ⟨_, _, _, _, rfl,
    ⟨wf, al, by omega, by rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)]; omega, hM⟩, by omega⟩)

/-! Entries 82 (`bytes32`), 94 (`uint128`) and 88 (`uint64`): the single
argument at offset 4 after the length check. -/

/-- One argument word decoded; memory unchanged, state kept. -/
abbrev Arg (b : Devm) (M : Mem) (S : List B256) (G c x : Nat) (o : Outcome) : Prop :=
  ∃ b' g, o = .returned (St b' (Nat.toB256 x :: S) M g) ∧ b'.state = b.state ∧ G ≤ g + c

theorem Arg.ret {c x : Nat} (o : Outcome) (h : Arg b M S G c x o) : ∃ D, o = .returned D :=
  let ⟨_, _, e, _⟩ := h; ⟨_, e⟩

/-- `bytes32` (entry 82). -/
theorem decodeWord (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_4016_c82
      (Arg b M S G 200 (cdw s 4)) := by
  have push := fork.rules_push0
  unfold t_4016_c82
  fpay 40
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4026_c82
  fpay 30
  cwalk 6
  rw [dataWord_eq, show (4:Nat) % 2^256 = 4 by norm_num]
  exact Reaches.ret ⟨_, _, rfl, rfl, by omega⟩

/-- `uint128` (entry 94). -/
theorem decodeExact (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (width : cdw s 4 < 2^128)
    (room : S.length ≤ 990) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_409e_c94
      (Arg b M S G 400 (cdw s 4)) := by
  have push := fork.rules_push0
  unfold t_409e_c94
  fpay 40
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_40ae_c94
  fpay 30
  cwalk 4
  refine Reaches.callRet (j := 160) (g := t_3cfc_c160) rfl
    (arg128_fwd (a := 4) (by decide) width (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg128 run
  have hx := (List.cons.inj (St.stack_inj e2)).1
  have hs := St.state_inj e2
  rw [show (4:Nat) % 2^256 = 4 by norm_num] at hx
  subst hx
  try unfold t_0460_c3
  fpay 31
  cwalk 6
  exact Reaches.ret ⟨_, _, rfl, hs, by omega⟩

/-- `uint64` (entry 88). -/
theorem decodeGroup (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (width : cdw s 4 < 2^64)
    (room : S.length ≤ 990) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_4210_c88
      (Arg b M S G 400 (cdw s 4)) := by
  have push := fork.rules_push0
  unfold t_4210_c88
  fpay 40
  cwalk 9
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · bad
  try unfold t_4220_c88
  fpay 30
  cwalk 4
  refine Reaches.callRet (j := 163) (g := t_3fbf_c163) rfl
    (arg64_fwd (a := 4) (by decide) width (by slen) (by omega)) Leaf1.ret fun D r run => ?_
  obtain ⟨_, _, _, e1, _⟩ := r
  cases e1
  obtain ⟨_, e2, _⟩ := arg64 run
  have hx := (List.cons.inj (St.stack_inj e2)).1
  have hs := St.state_inj e2
  rw [show (4:Nat) % 2^256 = 4 by norm_num] at hx
  subst hx
  try unfold t_0460_c3
  fpay 31
  cwalk 6
  exact Reaches.ret ⟨_, _, rfl, hs, by omega⟩

end Blanc.Lift.FlatSafeOwner.Views
