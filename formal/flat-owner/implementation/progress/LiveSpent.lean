import FlatV.LiveMemory
import FlatV.RetireHash

/-! The contract a forward walk of an internal function gives its caller:
the call returns, memory stays aligned and below the cap `L`, and the
gas spent, memory expansion included, is at most `c`. What the returned
state holds comes from the retirement proof's inversion results applied to
the constructed run (`Reaches.callRun`). -/
namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f g : SFunc} {G : Nat} {P : Outcome → Prop}

/-- Spent at most `c` from the potential, memory aligned and below `L`. -/
structure Spent (L c : Nat) (M : Mem) (G : Nat) (D : Devm) : Prop where
  al : D.memory.size % 32 = 0
  grow : M.size ≤ D.memory.size
  cap : D.memory.size ≤ L
  gas : G + calculateMemoryGasCost M.size ≤ D.gasLeft + calculateMemoryGasCost D.memory.size + c

/-- A return whose memory is unchanged. -/
theorem Spent.same {L c : Nat} {D : Devm} (al : M.size % 32 = 0) (cap : M.size ≤ L)
    (mem : D.memory = M) (gas : G ≤ D.gasLeft + c) : Spent L c M G D :=
  ⟨by rw [mem]; exact al, by rw [mem], by rw [mem]; exact cap, by rw [mem]; omega⟩

theorem Spent.weaken {L c c' : Nat} {D : Devm} (h : Spent L c M G D) (le : c ≤ c') : Spent L c' M G D :=
  ⟨h.al, h.grow, h.cap, by have := h.gas; omega⟩

/-- An internal call whose return state the callee's walk bounds; the
continuation also gets the callee's run, for the inversion results. -/
theorem Reaches.callRun {d : B256} {j : Nat} (hj : fs[j]? = some g) {Q : Devm → Prop}
    (callee : Reaches fs s (St b S M G) g (fun o => ∃ D, o = .returned D ∧ Q D))
    (k : ∀ D, Q D → SFunc.Run fs s (St b S M G) g (.returned D) → Reaches fs s D f P) :
    Reaches fs s (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  obtain ⟨o, ⟨D, rfl, q⟩, run⟩ := callee
  obtain ⟨o', p, run'⟩ := k D q (SFunc.RunExact.toRun run)
  exact ⟨o', p, rx_callRet hj run run'⟩

/-- A jump into another entry. -/
theorem Reaches.jump {d : B256} {j : Nat} (hj : fs[j]? = some g)
    (k : Reaches fs s (St b S M G) g P) :
    Reaches fs s (St b (d :: S) M (G + 8)) (.jump j) P :=
  Reaches.back (fun _ r => rx_jump hj r) k

/-- The state a `St` builds. -/
@[simp] theorem St.memory_eq {S : List B256} {M : Mem} {G : Nat} : (St b S M G).memory = M := rfl
@[simp] theorem St.gasLeft_eq {S : List B256} {M : Mem} {G : Nat} : (St b S M G).gasLeft = G := rfl
@[simp] theorem St.stack_eq {S : List B256} {M : Mem} {G : Nat} : (St b S M G).stack = S := rfl

/-- A return with one more word, memory unchanged, at most `c` spent. -/
abbrev Leaf1 (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' x g, o = .returned (St b' (x :: S) M g) ∧ G ≤ g + c

/-- A return with the arguments popped, memory unchanged, at most `c` spent. -/
abbrev Leaf0 (M : Mem) (S : List B256) (G c : Nat) (o : Outcome) : Prop :=
  ∃ b' g, o = .returned (St b' S M g) ∧ G ≤ g + c

/-- Memory after a callee: well formed, word aligned, grown, below the cap
`L`, with the free pointer at least 128 and inside memory. -/
structure After (L : Nat) (M m : Mem) : Prop where
  wf : Mem.Wf m
  al : m.size % 32 = 0
  grow : M.size ≤ m.size
  lo : 128 ≤ (FlatSafeOwner.mword m 64).toNat
  fin : (FlatSafeOwner.mword m 64).toNat ≤ m.size
  cap : m.size ≤ L

/-- A return with one more word, memory grown below `L`, at most `c` spent out of the potential. -/
abbrev Ret1 (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' x m g, o = .returned (St b' (x :: S) m g) ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

/-- A return with the arguments popped, memory grown below `L`, at most `c` spent out of the potential. -/
abbrev Ret0 (L c : Nat) (M : Mem) (S : List B256) (G : Nat) (o : Outcome) : Prop :=
  ∃ b' m g, o = .returned (St b' S m g) ∧ After L M m ∧
    G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + c

/-- `After` from a known free pointer. -/
theorem After.of {L q : Nat} {M m : Mem} (wf : Mem.Wf m) (al : m.size % 32 = 0) (grow : M.size ≤ m.size)
    (fp : FlatSafeOwner.mword m 64 = Nat.toB256 q) (lo : 128 ≤ q) (fin : q ≤ m.size) (cap : m.size ≤ L)
    (hL : L ≤ 2^32) : After L M m := by
  have e : (FlatSafeOwner.mword m 64).toNat = q := by
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by omega)]
  exact ⟨wf, al, grow, by omega, by omega, cap⟩

/-- `After` composes. -/
theorem After.trans {L L' : Nat} {M M' m : Mem} (h : After L' M' m) (grow : M.size ≤ M'.size) (le : L' ≤ L) :
    After L M m :=
  ⟨h.wf, h.al, by have := h.grow; omega, h.lo, h.fin, by have := h.cap; omega⟩

/-- The free pointer after a callee, as a number. -/
theorem After.fp {L : Nat} {M m : Mem} (_ : After L M m) :
    FlatSafeOwner.mword m 64 = Nat.toB256 (FlatSafeOwner.mword m 64).toNat :=
  (toB256_toNat _).symm

theorem Reaches.mono {D : Devm} {Q : Outcome → Prop} (h : Reaches fs s D f P) (pq : ∀ o, P o → Q o) :
    Reaches fs s D f Q :=
  let ⟨o, p, r⟩ := h
  ⟨o, pq o p, r⟩

/-- A call into an entry whose walk ends in a return. -/
theorem Reaches.callRet {d : B256} {j : Nat} (hj : fs[j]? = some g) {R : Outcome → Prop}
    (callee : Reaches fs s (St b S M G) g R) (ret : ∀ o, R o → ∃ D, o = .returned D)
    (k : ∀ D, R (.returned D) → SFunc.Run fs s (St b S M G) g (.returned D) → Reaches fs s D f P) :
    Reaches fs s (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  obtain ⟨o, r, run⟩ := callee
  obtain ⟨D, rfl⟩ := ret o r
  obtain ⟨o', p, run'⟩ := k D r (SFunc.RunExact.toRun run)
  exact ⟨o', p, rx_callRet hj run run'⟩

theorem Leaf1.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Leaf1 M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩
theorem Leaf0.ret {M : Mem} {S : List B256} {G c : Nat} (o : Outcome) (h : Leaf0 M S G c o) :
    ∃ D, o = .returned D := let ⟨_, _, e, _⟩ := h; ⟨_, e⟩
theorem Ret1.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret1 L c M S G o) :
    ∃ D, o = .returned D := let ⟨_, _, _, _, e, _⟩ := h; ⟨_, e⟩
theorem Ret0.ret {L c : Nat} {M : Mem} {S : List B256} {G : Nat} (o : Outcome) (h : Ret0 L c M S G o) :
    ∃ D, o = .returned D := let ⟨_, _, _, e, _⟩ := h; ⟨_, e⟩

/-- A later part of a walk, bounded from its own start. -/
theorem Ret1.from {L L' c c' : Nat} {M M' : Mem} {S : List B256} {G G' : Nat} {o : Outcome}
    (h : Ret1 L' c' M' S G' o) (grow : M.size ≤ M'.size)
    (gas : G + calculateMemoryGasCost M.size ≤ G' + calculateMemoryGasCost M'.size + (c - c')) (le : c' ≤ c)
    (hL : L' ≤ L) : Ret1 L c M S G o := by
  obtain ⟨b', x, m, g, e, af, gas'⟩ := h
  exact ⟨b', x, m, g, e, af.trans grow hL, by omega⟩

theorem Ret0.from {L L' c c' : Nat} {M M' : Mem} {S : List B256} {G G' : Nat} {o : Outcome}
    (h : Ret0 L' c' M' S G' o) (grow : M.size ≤ M'.size)
    (gas : G + calculateMemoryGasCost M.size ≤ G' + calculateMemoryGasCost M'.size + (c - c')) (le : c' ≤ c)
    (hL : L' ≤ L) : Ret0 L c M S G o := by
  obtain ⟨b', m, g, e, af, gas'⟩ := h
  exact ⟨b', m, g, e, af.trans grow hL, by omega⟩

theorem Outcome.returned_inj {D D' : Devm} (h : Outcome.returned D = .returned D') : D = D' := by
  cases h; rfl

theorem St.stack_inj {b b' : Devm} {S S' : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : S = S' := congrArg Devm.stack h
theorem St.memory_inj {b b' : Devm} {S S' : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : M = M' := congrArg Devm.memory h
theorem St.gas_inj {b b' : Devm} {S S' : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : G = G' := congrArg Devm.gasLeft h
theorem St.state_inj {b b' : Devm} {S S' : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : b.state = b'.state := by
  have e := congrArg Devm.state h
  exact e

/-! Byte round trip of a 32-byte list (as JauneConsensus.UInt, which the
implementation folder does not import). -/

private theorem live_u16_ofBytes_toNat (a b : UInt8) :
    (Jaune.UInt16.ofBytes a b).toNat = a.toNat * 256 + b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  simp only [Jaune.UInt16.ofBytes, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
  have h8 : UInt16.toNat 8 % 16 = 8 := rfl
  rw [h8, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    ← Jaune.Nat.mul_two_pow_add_eq_shl_or (by omega)]
  rfl

private theorem live_u16_toBytes_ofBytes (a b : UInt8) :
    Jaune.UInt16.toBytes (Jaune.UInt16.ofBytes a b) = [a, b] := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  have hn := live_u16_ofBytes_toNat a b
  simp only [Jaune.UInt16.toBytes, List.cons.injEq, and_true]
  constructor
  · apply UInt8.toNat_inj.mp
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, hn]
    have h8 : UInt16.toNat 8 % 16 = 8 := rfl
    rw [h8, Nat.shiftRight_eq_div_pow]; omega
  · apply UInt8.toNat_inj.mp
    simp only [UInt16.toNat_toUInt8, hn]; omega

private theorem live_u32_toBytes_halves (x y : UInt16) :
    Jaune.UInt32.toBytes ((x.toUInt32 <<< 16) ||| y.toUInt32) =
      Jaune.UInt16.toBytes x ++ Jaune.UInt16.toBytes y := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have hn : ((x.toUInt32 <<< 16) ||| y.toUInt32).toNat = x.toNat * 2 ^ 16 + y.toNat := by
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt16.toNat_toUInt32]
    have h : UInt32.toNat 16 % 32 = 16 := rfl
    rw [h, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      ← Jaune.Nat.mul_two_pow_add_eq_shl_or (by omega)]
  simp only [Jaune.UInt32.toBytes]
  congr 2
  · apply UInt16.toNat_inj.mp
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, hn]
    have h : UInt32.toNat 16 % 32 = 16 := rfl
    rw [h, Nat.shiftRight_eq_div_pow]; omega
  · apply UInt16.toNat_inj.mp
    simp only [UInt32.toNat_toUInt16, hn]; omega

private theorem live_u64_toBytes_halves (x y : UInt32) :
    Jaune.UInt64.toBytes ((x.toUInt64 <<< 32) ||| y.toUInt64) =
      Jaune.UInt32.toBytes x ++ Jaune.UInt32.toBytes y := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have hn : ((x.toUInt64 <<< 32) ||| y.toUInt64).toNat = x.toNat * 2 ^ 32 + y.toNat := by
    simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
    have h : UInt64.toNat 32 % 64 = 32 := rfl
    rw [h, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      ← Jaune.Nat.mul_two_pow_add_eq_shl_or (by omega)]
  simp only [Jaune.UInt64.toBytes]
  congr 2
  · apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hn]
    have h : UInt64.toNat 32 % 64 = 32 := rfl
    rw [h, Nat.shiftRight_eq_div_pow]; omega
  · apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, hn]; omega

private theorem live_u64_toBytes_ofBytes (a b c d e f g h : UInt8) :
    Jaune.UInt64.toBytes (Jaune.UInt64.ofBytes a b c d e f g h) = [a, b, c, d, e, f, g, h] := by
  rw [Jaune.UInt64.ofBytes_eq_halves, live_u64_toBytes_halves, Jaune.UInt32.ofBytes_eq_halves,
    Jaune.UInt32.ofBytes_eq_halves, live_u32_toBytes_halves, live_u32_toBytes_halves, live_u16_toBytes_ofBytes,
    live_u16_toBytes_ofBytes, live_u16_toBytes_ofBytes, live_u16_toBytes_ofBytes]
  rfl

/-- `toBytes ∘ toB256` is the identity on 32-byte lists. -/
theorem live_b256_toBytes_toB256 (l : Jaune.Bytes) (hl : l.length = 32) :
    (Jaune.Bytes.toB256 l).toBytes = l := by
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7,
     c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2, d3, d4, d5, d6, d7], _ =>
    simp only [Jaune.Bytes.toB256, Jaune.Bytes.toB256_go_eight_cons]
    simp only [Jaune.Bytes.toB256.go, Jaune.B256.toBytes, Jaune.B128.toBytes, live_u64_toBytes_ofBytes]
    rfl

/-- A 32-byte read is the word's bytes. -/
theorem read_word (M : Mem) (i : Nat) : (M.read i 32).1 = (FlatSafeOwner.mword M i).toBytes := by
  unfold FlatSafeOwner.mword
  rw [live_b256_toBytes_toB256 _ (by rw [read_fst, sliceD_length])]

theorem read_words2 (M : Mem) (i : Nat) :
    (M.read i 64).1 = (FlatSafeOwner.mword M i).toBytes ++ (FlatSafeOwner.mword M (i + 32)).toBytes := by
  rw [read_64, read_word, read_word]

theorem read_words3 (M : Mem) (i : Nat) :
    (M.read i 96).1 = (FlatSafeOwner.mword M i).toBytes ++ ((FlatSafeOwner.mword M (i + 32)).toBytes ++
      (FlatSafeOwner.mword M (i + 64)).toBytes) := by
  rw [read_96, read_word, read_word, read_word]

/-- A read of `32 * (k + 1)` bytes, word by word. -/
theorem read_succ (M : Mem) (i k : Nat) :
    (M.read i (32 + 32 * k)).1 = (FlatSafeOwner.mword M i).toBytes ++ (M.read (i + 32) (32 * k)).1 := by
  rw [read_split, read_word]

/-! Walk macros over the names `fork`, `L`, `hL`, `al`, `hM`, `wf` and `fp`
of the current memory facts (hygiene off on purpose): each write
re-introduces them for the new memory. -/

set_option hygiene false in
/-- `MSTORE` at `i` (not the free pointer); the pointer fact carries over. -/
macro "wr " i:term:max : tactic => `(tactic| (
  refine Reaches.mstoreP (i' := $i) (L := L) (by first | omega | (onorm <;> omega)) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp := (kk wf 64 (by omega)).trans fp
  replace vk := vk wf
  replace kk := kk wf
  have wf := wfk wf
  clear wfk top))

set_option hygiene false in
/-- `wr` that keeps the size bound `top : Mw.size ≤ max _ _`. -/
macro "wrt " i:term:max : tactic => `(tactic| (
  refine Reaches.mstoreP (i' := $i) (L := L) (by first | omega | (onorm <;> omega)) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp := (kk wf 64 (by omega)).trans fp
  replace vk := vk wf
  replace kk := kk wf
  have wf := wfk wf
  clear wfk))

set_option hygiene false in
/-- `MSTORE` of the free pointer `v`. -/
macro "wrfp " v:term:max : tactic => `(tactic| (
  refine Reaches.mstoreP (i' := 64) (L := L) (by onorm) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp : FlatSafeOwner.mword Mw 64 = Nat.toB256 $v := (vk wf).trans (by onorm <;> first | rfl | (congr 1; omega))
  replace kk := kk wf
  have wf := wfk wf
  clear wfk vk top))

set_option hygiene false in
/-- `wrfp` that keeps the size bound `top : Mw.size ≤ max _ 127`. -/
macro "wrfpt " v:term:max : tactic => `(tactic| (
  refine Reaches.mstoreP (i' := 64) (L := L) (by onorm) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mw gw al grow inn hM pot hcm wfk vk kk top
  have fp : FlatSafeOwner.mword Mw 64 = Nat.toB256 $v := (vk wf).trans (by onorm <;> first | rfl | (congr 1; omega))
  replace kk := kk wf
  have wf := wfk wf
  clear wfk vk))

set_option hygiene false in
/-- `MLOAD` of a word inside memory. -/
macro "rd " i:term:max : tactic => `(tactic| (
  refine Reaches.mread (i' := $i) (n := _) (by first | omega | (onorm <;> omega)) rfl al (by omega) (by wroom) ?_))

set_option hygiene false in
/-- `MLOAD` of the free pointer. -/
macro "rdfp" : tactic => `(tactic| (
  refine Reaches.mread (i' := 64) (n := _) (by onorm) rfl al (by omega) (by wroom) ?_
  rw [fp]))

set_option hygiene false in
/-- `KECCAK256` of a window inside memory, at a literal charge. -/
macro "kc " i:term:max sz:term:max c:num : tactic => `(tactic| (
  refine Reaches.keccak (i' := $i) (sz' := $sz) (n := _) (c := $c) (by first | omega | (onorm <;> omega))
    (by first | omega | (onorm <;> omega)) rfl al
    (by omega) (by decide) (by wroom) ?_))

set_option hygiene false in
/-- `fwalk` that also takes `BYTE`, `TIMESTAMP`, `ADDRESS` and `CHAINID` (needs `fork`). -/
macro "gwalk " n:num : tactic => `(tactic| iterate $n
  refine Reaches.back (fun _ h => by
    first | ostep | refine rx_not rfl (by wroom) ?_ | refine rx_div rfl (by wroom) ?_ | refine rx_byte rfl (by wroom) ?_ | refine rx_timestamp (by wroom) ?_ | refine rx_address (by wroom) ?_ | refine rx_chainid (rules_chainid fork) (by wroom) ?_
    exact h) ?_)

set_option hygiene false in
/-- Carry a word fact `h` about the memory before the last write across it. -/
macro "carry " h:ident j:term:max : tactic => `(tactic|
  replace $h := (kk $j (by first | omega | (onorm <;> omega))).trans $h)

/-- A word equation after normalisation, also when B256 subtraction wraps. -/
macro "wv" : tactic => `(tactic| first
  | rfl
  | (onorm <;> first | rfl | (congr 1; omega) |
      (apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega)))

set_option hygiene false in
/-- Close a walk with one returned word: the memory facts named as in the walk macros. -/
macro "ret1" : tactic => `(tactic|
  exact Reaches.ret ⟨_, _, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩)

set_option hygiene false in
/-- Close a walk that returns no word. -/
macro "ret0" : tactic => `(tactic|
  exact Reaches.ret ⟨_, _, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, by omega⟩)

set_option hygiene false in
/-- `SLOAD`, paid out of the gas left. -/
macro "sl" : tactic => `(tactic| refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_)

end Blanc.Lift.Forward
