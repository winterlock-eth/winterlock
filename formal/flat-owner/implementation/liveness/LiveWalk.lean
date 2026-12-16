import FlatV.BuildWalk
import FlatV.LiveCode

/-! Forward-walk steps shared by the liveness and progress proofs: both
arms of a branch, an internal call whose return state the callee walk
names, the callee's return, EXTCODESIZE with its access charge, and the
forgetful map from an exact run to a run (so that the inversion results
of the retirement proof describe a constructed run). -/
namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

variable {fs : List SFunc} {sevm : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f g : SFunc} {G : Nat} {P : Outcome → Prop}

theorem Reaches.branch_cases {d w : B256}
    (zero : w = 0 → Reaches fs sevm (St b S M G) f P)
    (succ : w ≠ 0 → Reaches fs sevm (St b S M G) g P) :
    Reaches fs sevm (St b (d :: w :: S) M (G + 10)) (.branch f g) P := by
  by_cases h : w = 0
  · exact Reaches.back (fun _ r => rx_bz h r) (zero h)
  · exact Reaches.back (fun _ r => rx_bs h r) (succ h)

theorem Reaches.branchTo_cases {d w : B256} {j : Nat} (hj : fs[j]? = some g)
    (zero : w = 0 → Reaches fs sevm (St b S M G) f P)
    (succ : w ≠ 0 → Reaches fs sevm (St b S M G) g P) :
    Reaches fs sevm (St b (d :: w :: S) M (G + 10)) (.branchTo f j) P := by
  by_cases h : w = 0
  · exact Reaches.back (fun _ r => rx_btz h r) (zero h)
  · exact Reaches.back (fun _ r => rx_branchTo_succ h hj r) (succ h)

/-- An internal call: the callee's walk names its return state. -/
theorem Reaches.call {d : B256} {j : Nat} (hj : fs[j]? = some g) {Q : Devm → Prop}
    (callee : Reaches fs sevm (St b S M G) g (fun o => ∃ D, o = .returned D ∧ Q D))
    (k : ∀ D, Q D → Reaches fs sevm D f P) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) (.callNext j f) P := by
  obtain ⟨o, ⟨D, rfl, q⟩, run⟩ := callee
  obtain ⟨o', p, run'⟩ := k D q
  exact ⟨o', p, rx_callRet hj run run'⟩

theorem Reaches.ret {d : B256} (h : P (.returned (St b S M G))) :
    Reaches fs sevm (St b (d :: S) M (G + 8)) .ret P :=
  ⟨_, h, rx_ret⟩

theorem Reaches.extcodesize {x : B256} (fork : CoveredFork sevm.benvStat.fork)
    (hroom : S.length < 1024) (gas : 2600 ≤ G)
    (k : ∀ g, g ≤ G → G ≤ g + 2600 → Reaches fs sevm (St (temporalAccountAccessBase b x.toAdr)
      ((b.getCode x.toAdr).size.toB256 :: S) M g) f P) :
    Reaches fs sevm (St b (x :: S) M G) (.next (.reg .extcodesize) f) P := by
  have le := FlatSafeOwner.Live.access_le b x.toAdr
  refine Reaches.pay _ (le.trans gas) fun g eq => ?_
  exact Reaches.back (fun _ r => rx_extcodesize fork hroom r) (k g (by omega) (by omega))

theorem bytesSliceD_length (xs : ByteArray) : ∀ (m n : Nat) (d : UInt8), (xs.sliceD m n d).length = n
  | _, 0, _ => rfl
  | m, n+1, d => by
    unfold ByteArray.sliceD
    split
    · simp only [List.length_cons, bytesSliceD_length xs (m+1) n d]
    · simp only [List.length_replicate]

/-- `RETURN` of a window inside memory halts. -/
theorem Reaches.returnIn {i sz : B256} {i' sz' n : Nat} (hi : i.toNat = i') (hsz : sz.toNat = sz')
    (hn : M.size = n) (h32 : n % 32 = 0) (hin : i' + sz' ≤ n) :
    Reaches fs sevm (St b (i :: sz :: S) M G) (.last .return_) (fun o => ∃ p, o = .halted p) :=
  let ⟨p, run⟩ := Halts.returnIn (fs := fs) (sevm := sevm) (b := b) (S := S) (G := G) hi hsz hn h32 hin
  ⟨_, ⟨p, rfl⟩, run⟩

/-- An exact run is a run. -/
theorem SFunc.RunExact.toRun {D : Devm} {o : Outcome} (h : SFunc.RunExact fs sevm D f o) :
    SFunc.Run fs sevm D f o := by
  induction h with
  | zero d h _ ih => exact .zero d (Devm.PopBurn.of_popBurnBy h) ih
  | succ d w hw h _ ih => exact .succ d w hw (Devm.PopBurn.of_popBurnBy h) ih
  | toZero d h _ ih => exact .toZero d (Devm.PopBurn.of_popBurnBy h) ih
  | toSucc d w hw hk h _ ih => exact .toSucc d w hw hk (Devm.PopBurn.of_popBurnBy h) ih
  | last h => exact .last h
  | next h _ ih => exact .next (Ninst.Run.of_runCompiled h) ih
  | dest h _ ih => exact .dest (Devm.Burn.of_burnBy h) ih
  | jump d hk h _ ih => exact .jump d hk (Devm.PopBurn.of_popBurnBy h) ih
  | ret d h => exact .ret d (Devm.PopBurn.of_popBurnBy h)
  | callHalt d hk h _ ih => exact .callHalt d hk (Devm.PopBurn.of_popBurnBy h) ih
  | callRet d hk h _ _ ih ih' => exact .callRet d hk (Devm.PopBurn.of_popBurnBy h) ih ih'
  | pcAt h _ ih => exact .pcAt ⟨.none, trivial, _, h⟩ h ih

/-- `MSTORE` with the new memory left opaque: its size, its
well-formedness, the word written and every word that does not overlap. -/
theorem Reaches.mwrite {i v : B256} {i' n n' c : Nat} (hi : i.toNat = i') (hn : M.size = n)
    (h32 : n % 32 = 0) (hn' : memExtSize n i' 32 = n')
    (hc : 3 + (calculateMemoryGasCost n' - calculateMemoryGasCost n) = c)
    (k : ∀ M', M'.size = n' → (Mem.Wf M → Mem.Wf M') → (Mem.Wf M → FlatSafeOwner.mword M' i' = v) →
      (Mem.Wf M → ∀ j, j + 32 ≤ i' ∨ i' + 32 ≤ j → FlatSafeOwner.mword M' j = FlatSafeOwner.mword M j) →
      Reaches fs sevm (St b S M' G) f P) :
    Reaches fs sevm (St b (i :: v :: S) M (G + c)) (.next (.reg .mstore) f) P := by
  refine Reaches.back (fun _ r => rx_mstoreN hi hn (by rw [hn']; exact hc) rfl r)
    (k _ ?_ (fun wf => wf.write _ _) ?_ ?_)
  · rw [Mem.size_write_of_size hn h32 (B256.length_toBytes v), hn']
  · intro wf
    unfold FlatSafeOwner.mword
    rw [read_write_self wf (B256.length_toBytes v).symm, B256.toB256_toBytes]
  · intro wf j hj
    unfold FlatSafeOwner.mword
    rw [read_write_disj wf (by rw [B256.length_toBytes]; omega)]

/-- `MLOAD` inside memory: the word read is `mword M i'`. -/
theorem Reaches.mread {i : B256} {i' n : Nat} (hi : i.toNat = i') (hn : M.size = n)
    (h32 : n % 32 = 0) (hin : i' + 32 ≤ n) (hroom : S.length < 1024)
    (k : Reaches fs sevm (St b (FlatSafeOwner.mword M i' :: S) M G) f P) :
    Reaches fs sevm (St b (i :: S) M (G + 3)) (.next (.reg .mload) f) P :=
  Reaches.back (fun _ r => rx_mloadN hi hn h32 hin rfl hroom r) k

/-- `KECCAK256` of a window inside memory. -/
theorem Reaches.keccak {i sz : B256} {i' sz' n c : Nat} (hi : i.toNat = i') (hsz : sz.toNat = sz')
    (hn : M.size = n) (h32 : n % 32 = 0) (hin : i' + sz' ≤ n) (hc : 30 + 6 * ceilDiv sz' 32 = c)
    (hroom : S.length < 1024)
    (k : Reaches fs sevm (St b (Bytes.keccak (M.read i' sz').1 :: S) M G) f P) :
    Reaches fs sevm (St b (i :: sz :: S) M (G + c)) (.next (.reg .keccak256) f) P :=
  Reaches.back (fun _ r => rx_keccakN hi hsz hn h32 hin hc rfl hroom r) k

/-- `Reaches.mwrite` at a known offset, size and charge; introduce the
new memory and its facts next. -/
macro "mw " i:num n:num n':num c:num : tactic => `(tactic|
  refine Reaches.mwrite (i' := $i) (n := $n) (n' := $n') (c := $c) rfl (by assumption) (by decide)
    (by decide) (by decide) ?_)

/-- `Reaches.mread` at a known offset in memory of a known size. -/
macro "mr " i:num n:num : tactic => `(tactic|
  refine Reaches.mread (i' := $i) (n := $n) rfl (by assumption) (by decide) (by decide) (by wroom) ?_)

/-- `MLOAD` of a word at a known offset in memory of a known size; the
value read stays a term. -/
macro "lread " i:num " memsz " n:num : tactic => `(tactic|
  fby rx_mloadN (i' := $i) (n := $n) rfl (by first | assumption |
    simp only [Mem.size_write_word_at, *] <;> decide)
    (by decide) (by decide) rfl (by wroom))

/-- `MSTORE` at a known offset in memory of a known size, with its charge. -/
macro "lwrite " i:num " memsz " n:num " fee " c:num : tactic => `(tactic|
  fby rx_mstoreN (i' := $i) (n := $n) (c := $c) rfl (by first | assumption |
    simp only [Mem.size_write_word_at, *] <;> decide)
    (by decide) rfl)

end Blanc.Lift.Forward
