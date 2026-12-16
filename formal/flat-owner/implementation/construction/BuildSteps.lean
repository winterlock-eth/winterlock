import FlatV.BuildWalk
import FlatV.LiveWalk
import Blanc.Lift.Deploy

/-! Forward steps for the constructor walk that carry the size of the
memory image along: a write or a code copy hands its continuation the new
size, so no step recomputes the size of a long write chain. -/
namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

variable {fs : List SFunc} {sevm : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {o : Outcome}

/-- `MSTORE` at a known offset over memory of a known size; the continuation
gets the size after the write. -/
theorem rx_mstoreS {i v : B256} {i' n n' c : Nat} (hi : i.toNat = i') (hn : M.size = n)
    (h32 : n % 32 = 0) (hn' : memExtSize n i' 32 = n')
    (hc : 3 + (calculateMemoryGasCost n' - calculateMemoryGasCost n) = c)
    (k : (M.write i' v.toBytes).size = n' → SFunc.RunExact fs sevm (St b S (M.write i' v.toBytes) G) f o) :
    SFunc.RunExact fs sevm (St b (i :: v :: S) M (G + c)) (.next (.reg .mstore) f) o := by
  refine rx_mstoreN hi hn (by rw [hn']; exact hc) rfl (k ?_)
  rw [Mem.size_write_of_size hn h32 (B256.length_toBytes v), hn']

/-- `CODECOPY` at a known offset over memory of a known size. -/
theorem rx_codecopyS {di si sz : B256} {d' s' l n n' c : Nat} (hd : di.toNat = d') (hs : si.toNat = s')
    (hl : sz.toNat = l) (hn : M.size = n) (h32 : n % 32 = 0) (hn' : memExtSize n d' l = n')
    (hc : 3 + 3 * ceilDiv l 32 + (calculateMemoryGasCost n' - calculateMemoryGasCost n) = c)
    (k : (M.write d' (sevm.code.sliceD s' l (Linst.toUInt8 .stop))).size = n' →
      SFunc.RunExact fs sevm (St b S (M.write d' (sevm.code.sliceD s' l (Linst.toUInt8 .stop))) G) f o) :
    SFunc.RunExact fs sevm (St b (di :: si :: sz :: S) M (G + c)) (.next (.reg .codecopy) f) o := by
  refine rx_codecopy ?_ (by rw [hd, hs, hl]) (k ?_)
  · rw [St.extCost_eq hn, hd, hl, hn']
    exact hc
  · rw [Mem.size_write_of_size hn h32 (bytesSliceD_length _ _ _ _), hn']

/-- `EXTCODEHASH`, its access charge named. -/
theorem rx_codehash {x : B256} (fork : CoveredFork sevm.benvStat.fork) (room : S.length < 1024)
    (k : SFunc.RunExact fs sevm (St (temporalAccountAccessBase b x.toAdr)
      (FlatSafeOwner.extHash b x.toAdr :: S) M G) f o) :
    SFunc.RunExact fs sevm (St b (x :: S) M (G + temporalAccountAccessCost b x.toAdr))
      (.next (.reg .extcodehash) f) o :=
  FlatSafeOwner.Live.rx_extcodehash fork room k

variable {P : Outcome → Prop}

theorem Reaches.mstoreS {i v : B256} {i' n n' c : Nat} (hi : i.toNat = i') (hn : M.size = n)
    (h32 : n % 32 = 0) (hn' : memExtSize n i' 32 = n')
    (hc : 3 + (calculateMemoryGasCost n' - calculateMemoryGasCost n) = c)
    (k : (M.write i' v.toBytes).size = n' → Reaches fs sevm (St b S (M.write i' v.toBytes) G) f P) :
    Reaches fs sevm (St b (i :: v :: S) M (G + c)) (.next (.reg .mstore) f) P := by
  have size : (M.write i' v.toBytes).size = n' := by
    rw [Mem.size_write_of_size hn h32 (B256.length_toBytes v), hn']
  obtain ⟨o', p, r⟩ := k size
  exact ⟨o', p, rx_mstoreS hi hn h32 hn' hc (fun _ => r)⟩

theorem Reaches.codecopyS {di si sz : B256} {d' s' l n n' c : Nat} (hd : di.toNat = d') (hs : si.toNat = s')
    (hl : sz.toNat = l) (hn : M.size = n) (h32 : n % 32 = 0) (hn' : memExtSize n d' l = n')
    (hc : 3 + 3 * ceilDiv l 32 + (calculateMemoryGasCost n' - calculateMemoryGasCost n) = c)
    (k : (M.write d' (sevm.code.sliceD s' l (Linst.toUInt8 .stop))).size = n' →
      Reaches fs sevm (St b S (M.write d' (sevm.code.sliceD s' l (Linst.toUInt8 .stop))) G) f P) :
    Reaches fs sevm (St b (di :: si :: sz :: S) M (G + c)) (.next (.reg .codecopy) f) P := by
  have size : (M.write d' (sevm.code.sliceD s' l (Linst.toUInt8 .stop))).size = n' := by
    rw [Mem.size_write_of_size hn h32 (bytesSliceD_length _ _ _ _), hn']
  obtain ⟨o', p, r⟩ := k size
  exact ⟨o', p, rx_codecopyS hd hs hl hn h32 hn' hc (fun _ => r)⟩

/-- An internal call; the continuation also gets the callee's run, for the
creation proof's inversion results. -/
theorem Reaches.callRun {d : B256} {j : Nat} {g : SFunc} (hj : fs[j]? = some g) {Q : Devm → Prop}
    (callee : Reaches fs sevm (St b S M G) g (fun o => ∃ D, o = .returned D ∧ Q D))
    (k : ∀ D, Q D → SFunc.Run fs sevm (St b S M G) g (.returned D) → Reaches fs sevm D f P) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  obtain ⟨o, ⟨D, rfl, q⟩, run⟩ := callee
  obtain ⟨o', p, run'⟩ := k D q (SFunc.RunExact.toRun run)
  exact ⟨o', p, rx_callRet hj run run'⟩

theorem cons_eq {a a' : B256} {l l' : List B256} (h : a = a') (t : l = l') : a :: l = a' :: l' := by
  rw [h, t]

/-- `Reaches.callRun` with the caller's stack shown equal to the one the
callee's walk is stated over (its words as numbers). -/
theorem Reaches.callRunS {d : B256} {j : Nat} {g : SFunc} {S' : List B256} (hS : S = S')
    (hj : fs[j]? = some g) {Q : Devm → Prop}
    (callee : Reaches fs sevm (St b S' M G) g (fun o => ∃ D, o = .returned D ∧ Q D))
    (k : ∀ D, Q D → SFunc.Run fs sevm (St b S' M G) g (.returned D) → Reaches fs sevm D f P) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  subst hS
  exact Reaches.callRun hj callee k

theorem Reaches.jump {d : B256} {j : Nat} {g : SFunc} (hj : fs[j]? = some g)
    (k : Reaches fs sevm (St b S M G) g P) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) (.jump j) P :=
  Reaches.back (fun _ r => rx_jump hj r) k

theorem Reaches.mono {D : Devm} {Q : Outcome → Prop} (h : Reaches fs sevm D f P) (pq : ∀ o, P o → Q o) :
    Reaches fs sevm D f Q :=
  let ⟨o, p, r⟩ := h
  ⟨o, pq o p, r⟩

/-- An internal call to a callee whose exact charge `c` (which may depend on
the state, as an account access does) is at most `B`: the walk goes on with
gas between `G - B - 8` and `G - 8`. -/
theorem Reaches.callBound {j c B : Nat} {g : SFunc} {D : Nat → Devm} {d : B256} (hj : fs[j]? = some g)
    (hc : c ≤ B) (hG : B + 8 ≤ G)
    (run : ∀ X, SFunc.RunExact fs sevm (St b S M (X + c)) g (.returned (D X)))
    (k : ∀ X, G ≤ X + B + 8 → X + 8 ≤ G → Reaches fs sevm (D X) f P) :
    Reaches fs sevm (St b (d :: S) M G) (.callNext j f) P := by
  obtain ⟨o, p, r⟩ := k (G - c - 8) (by omega) (by omega)
  refine ⟨o, p, ?_⟩
  rw [show G = G - c - 8 + c + 8 by omega]
  exact rx_callRet hj (run _) r

/-- `Reaches.callBound` with the caller's stack shown equal to the callee's. -/
theorem Reaches.callBoundS {j c B : Nat} {g : SFunc} {D : Nat → Devm} {d : B256} {S' : List B256}
    (hS : S = S') (hj : fs[j]? = some g) (hc : c ≤ B) (hG : B + 8 ≤ G)
    (run : ∀ X, SFunc.RunExact fs sevm (St b S' M (X + c)) g (.returned (D X)))
    (k : ∀ X, G ≤ X + B + 8 → X + 8 ≤ G → Reaches fs sevm (D X) f P) :
    Reaches fs sevm (St b (d :: S) M G) (.callNext j f) P := by
  subst hS
  exact Reaches.callBound hj hc hG run k

/-- An internal call to a callee walked exactly, the caller's stack shown
equal to the callee's. -/
theorem Reaches.callExactS {j : Nat} {g : SFunc} {D : Devm} {d : B256} {S' : List B256}
    (hS : S = S') (hj : fs[j]? = some g) (run : SFunc.RunExact fs sevm (St b S' M G) g (.returned D))
    (k : Reaches fs sevm D f P) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  subst hS
  obtain ⟨o, p, r⟩ := k
  exact ⟨o, p, rx_callRet hj run r⟩

/-- The memory of two equal frames. -/
theorem St.mem_eq {b b' : Devm} {S S' : List B256} {M M' : Mem} {G G' : Nat}
    (h : St b S M G = St b' S' M' G') : M = M' :=
  congrArg Devm.memory h

/-- `EXTCODEHASH`, its access charge at most 2,600. -/
theorem Reaches.codehash {x : B256} (fork : CoveredFork sevm.benvStat.fork) (room : S.length < 1024)
    (hG : 2600 ≤ G)
    (k : ∀ X, G ≤ X + 2600 → X ≤ G → Reaches fs sevm (St (temporalAccountAccessBase b x.toAdr)
      (FlatSafeOwner.extHash b x.toAdr :: S) M X) f P) :
    Reaches fs sevm (St b (x :: S) M G) (.next (.reg .extcodehash) f) P := by
  have le := FlatSafeOwner.Live.access_le b x.toAdr
  obtain ⟨o, p, r⟩ := k (G - temporalAccountAccessCost b x.toAdr) (by omega) (by omega)
  refine ⟨o, p, ?_⟩
  rw [show G = G - temporalAccountAccessCost b x.toAdr + temporalAccountAccessCost b x.toAdr by omega]
  exact rx_codehash fork room r

/-- A load warms its slot. -/
theorem mem_afterSload' (k' : B256) :
    (⟨sevm.currentTarget, k'⟩ : Adr × B256) ∈ (afterSload sevm b k').accessedStorageKeys := by
  unfold afterSload
  split
  · assumption
  · exact Std.HashSet.mem_insert_self

/-- `SSTORE` to the slot the frame just loaded: the slot is warm, so the
charge is at most 20,000 (a fresh nonzero set). -/
theorem Reaches.sstoreWarm {k' v : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (hstatic : sevm.isStatic = false) (hG : 22301 ≤ G)
    (k : ∀ G', G' ≤ G → G ≤ G' + 20000 →
      Reaches fs sevm (St (afterSstore sevm (afterSload sevm b k') k' v) S M G') f P) :
    Reaches fs sevm (St (afterSload sevm b k') (k' :: v :: S) M G) (.next (.reg .sstore) f) P := by
  have hc : sstoreCost sevm (afterSload sevm b k') k' v ≤ 20000 := by
    unfold sstoreCost
    rw [ite_eq_left (mem_afterSload' k')]
    unfold sstoreValueCost
    split_ifs <;> decide
  obtain ⟨p, q, hp⟩ := k (G - sstoreCost sevm (afterSload sevm b k') k' v) (by omega) (by omega)
  refine ⟨p, q, rx_split (sstoreCost sevm (afterSload sevm b k') k' v) (by omega) fun G' hG' => ?_⟩
  obtain rfl : G' = G - sstoreCost sevm (afterSload sevm b k') k' v := by omega
  exact rx_sstoreC hfork rfl (by simp only [gCallStipend]; omega) hstatic hp

/-- The announce function's return: its caller's stack `S`, at least `G`
gas left, and memory of 3,808 bytes with the free pointer at 0xe20. -/
def Done (G : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ D, o = .returned D ∧ ∃ b m g, D = St b S m g ∧ G ≤ g ∧ m.size = 3808 ∧ Mem.Wf m ∧
    FlatSafeOwner.mword m 64 = Nat.toB256 3616

theorem Done.mono {G G' : Nat} {S : List B256} {o : Outcome} (h : G ≤ G') (d : Done G' S o) : Done G S o :=
  let ⟨D, e, b, m, g, eq, le, rest⟩ := d
  ⟨D, e, b, m, g, eq, by omega, rest⟩

/-- A callee's return with `G` gas left and memory of `n` bytes. -/
def Back (G n : Nat) (o : Outcome) : Prop :=
  ∃ D, o = .returned D ∧ D.gasLeft = G ∧ D.memory.size = n

theorem back_ret {b : Devm} {S : List B256} {M : Mem} {G n : Nat} (sz : M.size = n) :
    Back G n (.returned (St b S M G)) :=
  ⟨_, rfl, rfl, sz⟩

/-- The registration library's zero check passes on a nonzero hash. -/
theorem neg_ne {x : Nat} (h : Nat.toB256 x ≠ 0) : (0 : B256) <<< B256.toNat 0 - Nat.toB256 x ≠ 0 := by
  rw [show (0 : B256) <<< B256.toNat 0 = Nat.toB256 0 by decide, sub_eq]
  intro e
  apply h
  have e2 := congrArg B256.toNat e
  rw [toNat_toB256', show (0 : B256).toNat = 0 by decide] at e2
  rw [← toB256_mod, show x % 2^256 = 0 by
    have lt := Nat.mod_lt x (show 0 < 2^256 by decide)
    simp only [Nat.reducePow, Nat.zero_mod] at e2 lt ⊢
    omega]
  decide

end Blanc.Lift.Forward

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward

set_option hygiene false in
/-- One straight-line step, with the fork's capabilities taken from the
hypotheses `zero` (PUSH0), `shifts` and `chain` (CHAINID) by name: a search
of the context would compare the goal with every earlier run hypothesis. -/
macro "bstep" : tactic => `(tactic| first
  | refine rx_dest ?_
  | refine rx_push rfl (by wroom) ?_
  | refine rx_push0 zero (by wroom) ?_
  | refine rx_dup rfl (by wroom) ?_
  | refine rx_swap rfl ?_
  | refine rx_pop ?_
  | refine rx_add (by wroom) ?_
  | refine rx_sub (by wroom) ?_
  | refine rx_mul rfl (by wroom) ?_
  | refine rx_lt rfl (by wroom) ?_
  | refine rx_gt rfl (by wroom) ?_
  | refine rx_eq rfl (by wroom) ?_
  | refine rx_iszero rfl (by wroom) ?_
  | refine rx_and rfl (by wroom) ?_
  | refine rx_or rfl (by wroom) ?_
  | refine rx_not rfl (by wroom) ?_
  | refine rx_shl rfl shifts (by wroom) ?_
  | refine rx_shr rfl shifts (by wroom) ?_
  | refine rx_callvalue (by wroom) ?_
  | refine rx_address (by wroom) ?_
  | refine rx_chainid chain (by wroom) ?_)

/-- `n` straight-line steps of an exact walk. -/
macro "bwalk " n:num : tactic => `(tactic| iterate $n bstep)

/-- `n` straight-line steps of a `Reaches` walk. -/
macro "rwalk " n:num : tactic => `(tactic| iterate $n
  refine Reaches.back (fun _ h => by bstep; exact h) ?_)

set_option hygiene false in
/-- `MSTORE` at `i` over memory of `n` bytes growing to `n'` for charge `c`;
the size fact `sz` is replaced by the new one. -/
macro "ws " i:num n:num n':num c:num : tactic => `(tactic|
  refine rx_mstoreS (i' := $i) (n := $n) (n' := $n') (c := $c) rfl sz (by decide) (by decide) (by decide)
    fun sz => ?_)

set_option hygiene false in
/-- `MLOAD` at `i` over memory of `n` bytes, the value left as read. -/
macro "rr " i:num n:num : tactic => `(tactic|
  refine rx_mloadN (i' := $i) (n := $n) rfl sz (by decide) (by decide) rfl (by wroom) ?_)

set_option hygiene false in
/-- `MLOAD` at `i` over memory of `n` bytes, the value `v` shown by `t`. -/
macro "rs " i:num n:num v:term:max t:term:max : tactic => `(tactic|
  refine rx_mloadN (i' := $i) (n := $n) (v := $v) rfl sz (by decide) (by decide) $t (by wroom) ?_)

set_option hygiene false in
/-- `KECCAK256` of `l` bytes at `i` inside memory of `n` bytes, the digest `v` shown by `t`. -/
macro "ks " i:num l:num n:num c:num v:term:max t:term:max : tactic => `(tactic|
  refine rx_keccakN (i' := $i) (sz' := $l) (n := $n) (c := $c) (v := $v) rfl rfl sz (by decide) (by decide)
    (by decide) $t (by wroom) ?_)

set_option hygiene false in
/-- `KECCAK256` of `l` bytes at `i`, the digest left as computed. -/
macro "kr " i:num l:num n:num c:num : tactic => `(tactic|
  refine rx_keccakN (i' := $i) (sz' := $l) (n := $n) (c := $c) rfl rfl sz (by decide) (by decide)
    (by decide) rfl (by wroom) ?_)

set_option hygiene false in
/-- `CODECOPY` of `l` bytes from code offset `s0` to `d` over memory of `n` bytes growing to `n'`. -/
macro "cc " d:num s0:num l:num n:num n':num c:num : tactic => `(tactic|
  refine rx_codecopyS (d' := $d) (s' := $s0) (l := $l) (n := $n) (n' := $n') (c := $c) rfl rfl rfl sz
    (by decide) (by decide) (by decide) fun sz => ?_)

set_option hygiene false in
/-- `cc` in a `Reaches` walk. -/
macro "fcc " d:num s0:num l:num n:num n':num c:num : tactic => `(tactic|
  refine Reaches.codecopyS (d' := $d) (s' := $s0) (l := $l) (n := $n) (n' := $n') (c := $c) rfl rfl rfl sz
    (by decide) (by decide) (by decide) fun sz => ?_)

set_option hygiene false in
/-- `ws` in a `Reaches` walk. -/
macro "fws " i:num n:num n':num c:num : tactic => `(tactic|
  refine Reaches.mstoreS (i' := $i) (n := $n) (n' := $n') (c := $c) rfl sz (by decide) (by decide) (by decide)
    fun sz => ?_)

set_option hygiene false in
/-- `rr` in a `Reaches` walk. -/
macro "frr " i:num n:num : tactic => `(tactic|
  fby rx_mloadN (i' := $i) (n := $n) rfl sz (by decide) (by decide) rfl (by wroom))

set_option hygiene false in
/-- `rs` in a `Reaches` walk. -/
macro "frs " i:num n:num v:term:max t:term:max : tactic => `(tactic|
  fby rx_mloadN (i' := $i) (n := $n) (v := $v) rfl sz (by decide) (by decide) $t (by wroom))

set_option hygiene false in
/-- `ks` in a `Reaches` walk. -/
macro "fks " i:num l:num n:num c:num v:term:max t:term:max : tactic => `(tactic|
  fby rx_keccakN (i' := $i) (sz' := $l) (n := $n) (c := $c) (v := $v) rfl rfl sz (by decide) (by decide)
    (by decide) $t (by wroom))

set_option hygiene false in
/-- `kr` in a `Reaches` walk. -/
macro "fkr " i:num l:num n:num c:num : tactic => `(tactic|
  fby rx_keccakN (i' := $i) (sz' := $l) (n := $n) (c := $c) rfl rfl sz (by decide) (by decide)
    (by decide) rfl (by wroom))

/-- A stack-length side condition. -/
macro "blen" : tactic => `(tactic| ((try simp only [List.length_cons, List.length_set, List.length_nil]); omega))

/-- A caller's stack matched against a callee's, its words as numbers:
each word by evaluation, the rest by unification. -/
macro "stk" : tactic => `(tactic| (
  try simp only [List.set, Fin.val_one, Fin.isValue]
  repeat (first | (with_reducible rfl) | refine Forward.cons_eq (by first | (with_reducible rfl) | decide) ?_)))

/-- A load of a word written before it in the same walk: the reads go
through the later writes. -/
macro "mval" : tactic => `(tactic| (
  mem_simp
  first | done | (simp only [B256.toB256_toBytes]; done) | decide))

/-- A load of a word the hypothesis `h` names, through the writes after it. -/
macro "mvalh " h:term:max : tactic => `(tactic| first | (mem_simp; exact $h) | exact $h)

end Blanc.Lift.Init.Member
