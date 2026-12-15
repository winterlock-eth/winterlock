import FlatV.ViewRead

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def abiHead (digest epoch count : Nat) := toU8 (be 32 digest ++ be 32 epoch ++ be 32 count)

theorem maskWord {x n : Nat} (width : n < 256) (small : x < 2^n) :
    Nat.toB256 x &&& Nat.toB256 (2^n-1) = Nat.toB256 x := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) width
  rw [and_eq,Nat.mod_eq_of_lt (by omega : x < 2^256),
    Nat.mod_eq_of_lt (by omega : 2^n-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt small]

/-- At these fixed offsets encoding appends one aligned word per store. -/
macro "appendWord " off:num " withSize " sz:term : tactic => `(tactic|
  refine rx_mstoreN (i' := $off) (c := 6) rfl $sz rfl rfl ?_)

theorem encodeHead {digest epoch count : Nat} (wf : Mem.Wf M) (size : M.size = 320)
    (fp : mword M 64 = Nat.toB256 320) (a : mword M 224 = Nat.toB256 digest)
    (e : mword M 256 = Nat.toB256 epoch) (c : mword M 288 = Nat.toB256 count)
    (he : epoch < 2^64) (hc : count < 2^64) :
    ∃ m, SFunc.RunExact prog s (St b [Nat.toB256 320,Nat.toB256 224,Nat.toB256 475,tag] M (G+131))
      t_2e3c_c127 (.returned (St b [Nat.toB256 416,tag] m G)) ∧
      m.size = 416 ∧ mword m 64 = Nat.toB256 320 ∧ (m.read 320 96).1 = abiHead digest epoch count := by
  refine ⟨(((M.write 320 (Nat.toB256 digest).toBytes).write 352
    (Nat.toB256 epoch).toBytes).write 384 (Nat.toB256 count).toBytes),?_,?_⟩
  · owalk 8
    refine rx_mloadN (i' := 224) rfl size rfl (by decide) a (by wroom) ?_
    owalk 1
    appendWord 320 withSize size
    have sz : (M.write 320 (Nat.toB256 digest).toBytes).size = 352 := by
      rw [Mem.size_write_word_at,size]; rfl
    owalk 4
    refine rx_mloadN (i' := 256) (v := Nat.toB256 epoch) rfl sz rfl (by decide)
      (by mem_simp; exact e) (by wroom) ?_
    refine rx_and (maskWord (by decide) he) (by wroom) ?_
    owalk 3
    appendWord 352 withSize sz
    have sz' : ((M.write 320 (Nat.toB256 digest).toBytes).write 352 (Nat.toB256 epoch).toBytes).size = 384 := by
      rw [Mem.size_write_word_at,sz]; rfl
    owalk 4
    refine rx_mloadN (i' := 288) (v := Nat.toB256 count) rfl sz' rfl (by decide)
      (by mem_simp; exact c) (by wroom) ?_
    refine rx_and (maskWord (by decide) hc) (by wroom) ?_
    owalk 3
    appendWord 384 withSize sz'
    owalk 2
    refine rx_jump (j := 7) (g := t_0855_c7) rfl ?_
    owalk 5
    exact rx_ret
  refine ⟨?_,?_,?_⟩
  · simp only [Mem.size_write_word_at,size]; rfl
  · unfold mword; mem_simp; exact fp
  · mem_simp
    simp only [abiHead,toU8_append,List.append_assoc]

end Blanc.Lift.FlatSafeOwner.Views
