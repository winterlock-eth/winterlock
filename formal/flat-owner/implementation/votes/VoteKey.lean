import FlatV.VoteSlice
import FlatV.LiveD6
import FlatV.LiveVerifyTable
import FlatV.SignIndexArithmetic

/-! Word lemmas `_vote` uses for its index and window checks, and the 8-bit
decrement (entry 150) for `height - 1`. `_verify` (122) is the key's
`VerifyWalk` ([LiveVerifyWalk](../progress/LiveVerifyWalk.lean)). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem ltCheck_one {a z : B256} (h : a.toNat < z.toNat) : (a <? z) = 1 := by
  simp only [B256.ltCheck]
  exact ite_eq_left (B256.lt_iff_toNat_lt_toNat.mpr h)

theorem low8l {a : Nat} (h : a < 256) : Bytes.toB256 [255] &&& Nat.toB256 a = Nat.toB256 a := by
  rw [lit255, low8', toNat_toB256']
  congr 1
  omega

theorem low64l {a : Nat} (h : a < 2^64) :
    Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] &&& Nat.toB256 a = Nat.toB256 a := by
  onorm
  rw [and64l, Nat.mod_eq_of_lt h]

theorem shl1 {k : Nat} (hk : k < 256) : Bytes.toB256 [1] <<< (Nat.toB256 k).toNat = Nat.toB256 (2^k) := by
  rw [toNat_toB256', Nat.mod_eq_of_lt (by omega), show Bytes.toB256 [1] = Nat.toB256 1 by onorm, shl_eq,
    Nat.one_mul]

/-- `(255 & h) - (255 & 1)` is `h - 1` for `1 ≤ h < 256`. -/
theorem dec8 {h : Nat} (lo : 1 ≤ h) (hi : h < 256) :
    (Bytes.toB256 [255] &&& Nat.toB256 h) - (Bytes.toB256 [255] &&& Nat.toB256 1) = Nat.toB256 (h - 1) := by
  rw [lit255, low8', low8', toNat_toB256', toNat_toB256']
  simp only [Nat.reducePow]
  rw [sub_lit (by omega) (by omega)]
  congr 1
  omega

/-- Entry 150, `uint8` subtraction, for `h - 1` with `1 ≤ h < 256`. -/
theorem dec150_fwd {h : Nat} (fork : CoveredFork s.benvStat.fork) (lo : 1 ≤ h) (hi : h < 256)
    (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 h :: Nat.toB256 1 :: tag :: S) M G) t_4ae5_c150 (Leaf1B M S G 200) := by
  have push := fork.rules_push0
  unfold t_4ae5_c150
  fpay 60
  swalk 14
  rw [dec8 lo hi]
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h' => ?_) (fun _ => ?_)
  · exfalso
    rw [gtCheck_zero] at h'
    · revert h'
      decide
    · rw [lit255, toNat_toB256', toNat_toB256']
      simp only [Nat.reducePow]
      omega
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
