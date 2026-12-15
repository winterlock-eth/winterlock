import OwnerEvm.Norm
import OwnerEvm.Walk

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {u d : Devm} {M : Mem} {S : List B256}

def Good (d : Devm) := ∃ x xs, d.stack = x :: xs ∧ x ≠ 0

theorem Good.ne {x : B256} (h : Good d) (st : d.stack = x :: S) : x ≠ 0 := by
  obtain ⟨_,_,a,n⟩ := h
  rw [st] at a
  exact (List.cons.inj a).1.symm ▸ n

/-- The compiler's bool-to-word wrapper shared by the adapter and the guard. -/
def boolReturn : SFunc :=
  let finish := SFunc.dest (.next (.push [0x40] (by decide)) (.next (.reg .mload)
    (.next (.reg (.dup 0)) (.next (.reg (.swap 1)) (.next (.reg .sub)
    (.next (.reg (.swap 0)) (.last .return_)))))))
  .dest (.next (.push [0x40] (by decide)) (.next (.reg .mload) (.next (.reg (.swap 0))
    (.next (.reg .iszero) (.next (.reg .iszero) (.next (.reg (.dup 1)) (.next (.reg .mstore)
    (.next (.push [0x20] (by decide)) (.next (.reg .add) finish)))))))))

private theorem nonzero (fp finalPtr : B256)
    (out : (((M.write fp.toNat (Nat.toB256 0).toBytes).read finalPtr.toNat
      (Nat.toB256 32 + fp - finalPtr).toNat).1 = toU8 (be 32 1))) : False := by
  have length := congrArg List.length out
  simp only [Mem.read,Array.sliceD_eq_map,List.length_map,List.length_range,
    show (toU8 (be 32 1)).length = 32 from rfl] at length
  rw [length] at out
  have equal : finalPtr.toNat = fp.toNat := by
    have := B256.toNat_lt finalPtr
    have := B256.toNat_lt fp
    rw [← toB256_toNat fp,← toB256_toNat finalPtr] at length
    onorm at length
    omega
  rw [equal] at out
  have word := (Blanc.Lift.Mem.memWord_write_word M fp.toNat (Nat.toB256 0)).1
  unfold memWord at word
  rw [out] at word
  exact (by decide : (toU8 (be 32 1)).toB256 ≠ Nat.toB256 0) word

theorem bool_return {prog : List SFunc} (p : SFunc.RunCut prog s [] u boolReturn (.done (.halted d)))
    (out : d.output = toU8 (be 32 1)) : Good u := by
  cases hs : u.stack with
  | nil =>
    rw [St.self hs (rfl : u.memory = u.memory)] at p
    obtain ⟨_,p⟩ := ric_dest p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_push step
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_mload step
    obtain ⟨_,step,_⟩ := ric_next p
    have fail := of_run_swap step
    cases fail
  | cons x xs =>
    refine ⟨x,xs,hs,?_⟩
    rintro rfl
    rw [St.self hs (rfl : u.memory = u.memory)] at p
    ow at p
    obtain ⟨_,eq,answer,_⟩ := ric_return p
    cases eq
    rw [answer] at out
    simp only [read_snd,read_extend] at out
    exact nonzero _ _ out

end Blanc.Lift.FlatSafeOwner
