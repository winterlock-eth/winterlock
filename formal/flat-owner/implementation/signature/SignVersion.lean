import FlatV.SignAbi
import FlatV.RetireHash
import OwnerEvm.ReturnWord
import Flat.Safe.Version

/-! The Safe version gate of the legacy entry (`_safeFrom14`, entry 184 with its join 31).
The owner asks its caller `VERSION()` with all remaining gas and copies back at most 96 bytes
to the free pointer, which it does not move. A nonzero result means the static call succeeded
with exactly 96 bytes whose three words pass `Flat.Safe.Version.from14`, the model's word-level
statement of the gate. -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The 32-byte word at byte `i` of a returned byte string. -/
def answerWord (out : Bytes) (i : Nat) : Nat := (Bytes.toB256 (out.sliceD i 32 0)).toNat

/-- A successful answer `out` to `VERSION()`, as the model's word-level `Answer`. -/
def versionAnswer (out : Bytes) : Flat.Safe.Version.Answer :=
  ⟨true, out.length, answerWord out 0, answerWord out 32, answerWord out 64⟩

/-- The selector of `VERSION()`. -/
def versionSelector : Bytes := [0xff, 0xa1, 0xad, 0x74]

/-- The caller answered `VERSION()` successfully, and the gate accepts the answer. -/
def From14 (s : Sevm) (b : Devm) : Prop :=
  ∃ out : Bytes, StaticAnswered s b s.caller versionSelector out ∧
    Flat.Safe.Version.from14 (versionAnswer out) = true

theorem and_left {x y : B256} (h : x &&& y ≠ 0) : x ≠ 0 := by
  intro hx
  apply h
  apply B256.toNat_inj
  rw [B256.toNat_and, hx, B256.toNat_zero, Nat.zero_and]

theorem and_right {x y : B256} (h : x &&& y ≠ 0) : y ≠ 0 := by
  intro hy
  apply h
  apply B256.toNat_inj
  rw [B256.toNat_and, hy, B256.toNat_zero, Nat.and_zero]

theorem or_zero {x y : B256} (h : x ||| y = 0) : x = 0 ∧ y = 0 := by
  have e := congrArg B256.toNat h
  rw [B256.toNat_or, B256.toNat_zero] at e
  obtain ⟨a,b⟩ := Nat.or_eq_zero_iff.mp e
  exact ⟨B256.toNat_inj _ _ (a.trans B256.toNat_zero.symm),B256.toNat_inj _ _ (b.trans B256.toNat_zero.symm)⟩

theorem flags_and {a c : Prop} [Decidable a] [Decidable c]
    (h : Nat.toB256 ((if a then 1 else 0) &&& (if c then 1 else 0)) ≠ 0) : a ∧ c := by
  by_cases ha : a
  · by_cases hc : c
    · exact ⟨ha,hc⟩
    · simp only [ha, hc, ite_true, ite_false, Nat.and_zero] at h
      exact absurd (by decide) h
  · simp only [ha, ite_false, Nat.zero_and] at h
    exact absurd (by decide) h

theorem flag_off {c : Prop} [Decidable c] (h : Nat.toB256 (if c then 1 else 0) = 0) : ¬ c :=
  (flag_eq_zero c).mp h

theorem versionRun {f n : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (96+n))
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_1c7b_c184 (.returned d)) :
    ∃ v : B256, d.stack = v :: S ∧ d.getStor = b.getStor ∧ CodeKept b d ∧ Room d.memory f (96+n) ∧
      Keeps M d.memory f ∧ (v ≠ 0 → From14 s b) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  ocall p with u success out post bound answered code
  have st : u.getStor = b.getStor := funext post.stor
  have e1 : (Nat.toB256 f).toNat = f := by rw [toNat_toB256']; omega
  have e2 : (Nat.toB256 96).toNat = 96 := rfl
  have e3 : (Nat.toB256 4).toNat = 4 := rfl
  simp only [e1,e2,e3] at p answered
  have rd := post.returnData
  ow at p
  obrto p with gate
  · have flags := post.flag
    rw [rd] at gate
    have g1 := eqCheck_eq_zero gate
    have one : success = Nat.toB256 1 := by
      rcases flags with h | h
      · rw [h] at g1
        onorm at g1
        simp at g1
      · rw [h]; rfl
    rw [one] at g1
    onorm at g1
    have len : out.length = 96 := by
      by_contra ne
      rw [ite_eq_right ne] at g1
      simp at g1
    have whole : out.take 96 = out := List.take_of_length_le (by omega)
    rw [whole] at p
    have yes := answered (by rw [one]; rfl)
    ow at p
    onorm at p
    have sub (i : Nat) : f + i - f = i := by omega
    simp (disch := mem_disch) only [read_snd, read_extend, read_write_in, sub, List.set] at p
    have word (i : Nat) : Bytes.toB256 (out.sliceD i 32 0) = Nat.toB256 (answerWord out i) :=
      (toB256_toNat _).symm
    simp only [word] at p
    onorm at p
    simp only [Nat.sub_self] at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    refine ⟨_,by rw [St.stack],?_,code,?_,?_,?_⟩
    · funext a
      rw [St_getStor]
      exact congrFun st a
    · rw [St.memory]
      refine ⟨by mem_disch,?_,lo,hi⟩
      mem_simp
      exact fp
    · intro i l h
      rw [St.memory]
      unfold mword
      mem_simp
    intro hv
    have hA := flags_and (and_left hv)
    have hB := eqCheck_ne_zero (and_right hv)
    rw [← zero_b256] at hB
    obtain ⟨h12,h45⟩ := or_zero hB
    obtain ⟨h1,h23⟩ := or_zero h12
    obtain ⟨h2,h3⟩ := or_zero h23
    obtain ⟨h4,h5⟩ := or_zero h45
    have n1 := flag_off h1
    have n2 := flag_off h2
    have n3 := flag_off h3
    have n4 := flag_off h4
    have n5 := flag_off h5
    have aw (i : Nat) : answerWord out i % 2^256 = answerWord out i := Nat.mod_eq_of_lt (B256.toNat_lt _)
    simp only [Nat.reducePow] at aw
    simp only [aw] at hA n1 n2 n3 n4 n5
    refine ⟨out,?_,?_⟩
    · mem_simp at yes
      rw [Nat.sub_self, toAdr_toB256,
        show (Nat.toB256 0xffa1ad7400000000000000000000000000000000000000000000000000000000).toBytes.sliceD 0 4 0 =
          versionSelector from by decide +kernel] at yes
      exact yes
    · unfold Flat.Safe.Version.from14 versionAnswer Flat.Safe.Version.old
      simp only [Nat.reducePow]
      simp [len, hA.1, hA.2, n1, n2, n3, n4, n5]
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have tl : (out.take 96).length ≤ 96 := List.length_take_le ..
    refine ⟨0,?_,?_,code,?_,?_,fun h => (h rfl).elim⟩
    · rw [St.stack]; rfl
    · funext a
      rw [St_getStor]
      exact congrFun st a
    · rw [St.memory]
      refine ⟨by mem_disch,?_,lo,hi⟩
      mem_simp
      exact fp
    · intro i l h
      rw [St.memory]
      unfold mword
      mem_simp

end Blanc.Lift.FlatSafeOwner.Sign
