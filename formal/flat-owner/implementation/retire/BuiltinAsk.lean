import FlatV.RetireLoad

/-! `Profiles._ask`: the one STATICCALL of a built-in profile's check, made by the
owner itself to the pinned verifier with a 3,000,000 gas bound and a one-word
output window. Success needs a successful call whose first returned word is the
expected one: exactly 32 bytes when `exact` is set (leanSPHINCS-f), at least 32
otherwise (the Solidity decoders of the other two adapters accept more). -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Names the memory of a walk so that later steps see a variable. -/
theorem freshMem {fs : List SFunc} {sevm : Sevm} {C : List Nat} {b : Devm} {S : List B256} {m : Mem} {G : Nat}
    {f : SFunc} {r : Seg} (p : SFunc.RunCut fs sevm C (St b S m G) f r) :
    ∃ m', m = m' ∧ SFunc.RunCut fs sevm C (St b S m' G) f r := ⟨m, rfl, p⟩

/-- What `_ask` sends: the `mload(data)` bytes after the length word of `data`. -/
def askInput (m : Mem) (data : B256) :=
  ((m.read data.toNat 32).2.read (data + Nat.toB256 32).toNat (m.read data.toNat 32).1.toB256.toNat).1

/-- The verifier answered: the call succeeded, its first word is `expected`, and its
length is exactly 32 when `exact` is set, at least 32 otherwise. -/
def Asked (s : Sevm) (b : Devm) (verifier : B256) (input : Bytes) (expected exact : B256) : Prop :=
  ∃ out, StaticAnswered s b verifier.toAdr input out ∧ 32 ≤ out.length ∧
    Bytes.toB256 (out.take 32) = expected ∧ (exact ≠ 0 → out.length = 32)

theorem and_ne_zero {f v : B256} (h : f &&& v ≠ 0) : f ≠ 0 ∧ v ≠ 0 := by
  constructor
  · rintro rfl
    apply h
    rw [← toB256_toNat v]
    onorm
    simp
  · rintro rfl
    apply h
    rw [← toB256_toNat f]
    onorm
    simp

theorem or_ne_zero {f v : B256} (h : f ||| v ≠ 0) : f ≠ 0 ∨ v ≠ 0 := by
  by_contra both
  simp only [not_or, not_not] at both
  obtain ⟨rfl,rfl⟩ := both
  exact h (by decide)

theorem askRun {exact expected data verifier : B256} (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M)
    (run : SFunc.Run prog s (St b (exact :: expected :: data :: verifier :: tag :: S) M G) t_3c21_c155
      (.returned d)) :
    ∃ v, d.stack = v :: S ∧ d.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧ Scratch M d.memory ∧
      (v ≠ 0 → Asked s b verifier (askInput M data) expected exact) := by
  have p := run.cut
  ow at p
  ocall p with u flag out post size answered code
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have short : (List.take (Bytes.toB256 [32]).toNat out).length ≤ 32 := by
    rw [List.length_take]
    exact Nat.min_le_left _ _
  refine ⟨_,rfl,?_,code,?_,?_⟩
  · funext a
    exact post.stor a
  · rw [St.memory]
    refine ⟨by mem_disch,fun i lo => ?_⟩
    unfold mword
    onorm
    mem_simp
  intro ne
  obtain ⟨fw,count⟩ := and_ne_zero ne
  obtain ⟨yes,word⟩ := and_ne_zero fw
  have one : flag = 1 := post.flag.resolve_left yes
  have result := answered one
  rw [post.returnData] at count
  have lens : 32 ≤ out.length ∧ (exact ≠ 0 → out.length = 32) := by
    rcases or_ne_zero count with c | c
    · have full : out.length = 32 := out_length size (by decide) (eqCheck_ne_zero c)
      exact ⟨by omega, fun _ => full⟩
    · obtain ⟨z,g⟩ := and_ne_zero c
      have z := eqCheck_ne_zero z
      have g' : Nat.toB256 out.length >? Nat.toB256 32 ≠ 0 := g
      rw [gtCheck_eq] at g'
      have h := (word_ne_zero _).mp g'
      simp only [Nat.reducePow] at size
      refine ⟨?_,fun e => (e z).elim⟩
      split at h
      · omega
      · simp at h
  refine ⟨out,?_,lens.1,?_,lens.2⟩
  · onorm at result
    unfold askInput
    exact result
  have w := eqCheck_ne_zero word
  onorm at w
  rw [read_write_self (by mem_disch) (by rw [List.length_take]; omega)] at w
  exact w

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.askRun
