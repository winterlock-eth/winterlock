import FlatV.ConfigFinish
import FlatV.ConfigPack

/-! The retirement branch of `configure` (`enable` false): `status[id].retired = true`
sets byte 8 of the status word, then the common tail. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Storage after retirement: only the status word of `id` changes, in its retirement byte. -/
def wrRetire (id : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % 2^256 = mapSlot id 5 % 2^256 then put 64 8 (w (mapSlot id 5)) 1 else w j

private theorem mark {x : Nat} (hx : x < 2^256) :
    (18446744073709551616 |||
      (115792089237316195423570985008687907853269984665640564034753664269117193977855 &&& x)) =
      put 64 8 x 1 := by
  have m : (115792089237316195423570985008687907853269984665640564034753664269117193977855 : Nat) =
      2^72 * (2^184 - 1) ||| (2^64 - 1) := by
    rw [← Nat.two_pow_add_eq_or_of_lt (i := 72) (by decide : 2^64 - 1 < 2^72)]
    decide
  have high : x &&& (2^72 * (2^184 - 1)) = 2^72 * (x / 2^72) := by
    rw [Nat.mul_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^72 < 2^184), Nat.mul_comm]
  have low : x &&& (2^64 - 1) = x % 2^64 := and_low_mask x 64
  rw [m, Nat.and_comm, Nat.and_or_distrib_left, high, low, ← Nat.or_assoc]
  have h1 : (18446744073709551616 ||| 2^72 * (x / 2^72)) = 2^64 * (2^8 * (x / 2^72) + 1) := by
    rw [Nat.two_pow_add_eq_or_of_lt (i := 8) (by decide : 1 < 2^8), Nat.mul_comm (2^64), ← Nat.shiftLeft_eq,
      Nat.shiftLeft_or_distrib, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.or_comm]
    congr 1
    simp only [Nat.reducePow]
    omega
  rw [h1, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x (by decide : 0 < 2^64))]
  unfold put
  simp only [Nat.reducePow, Nat.reduceAdd]
  omega

private theorem markWord {x : Nat} (hx : x < 2^256) :
    (Nat.toB256 18446744073709551616 |||
      Nat.toB256 (115792089237316195423570985008687907853269984665640564034753664269117193977855 &&& x)) =
      Nat.toB256 (put 64 8 x 1) := by
  apply B256.toNat_inj
  rw [B256.toNat_or, toNat_toB256', toNat_toB256', toNat_toB256',
    Nat.mod_eq_of_lt (by decide : 18446744073709551616 < 2^256),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hx),
    Nat.mod_eq_of_lt (put_lt hx (by decide : 1 < 2^8) (by decide : 64 + 8 ≤ 256)), mark hx]

theorem retire {id survivor enable f n : Nat} {sg signer : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (managerSpace + (32+n))) (hv : survivor < 2^128) (he : enable < 2)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 id :: Nat.toB256 survivor :: sg :: Nat.toB256 enable ::
      Nat.toB256 36 :: signer :: tag :: S) M G) t_05f6_c107 (.done (.returned d))) :
    sto d s.currentTarget = wrRetire id (sto b s.currentTarget) ∧ (∀ x, d.getCode x = b.getCode x) ∧
      Manager s d (Nat.toB256 survivor) ∧ d.logs = b.logs ++ [configuredLog s id enable] := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := p0
  ow at p
  onorm at p
  okec at p
  ow at p
  onorm at p
  simp only [scratch] at p
  have sc := scratch_hash wf (Nat.toB256 id) (Nat.toB256 5)
  rw [markWord (sto_lt ..)] at p
  obtain ⟨mgr,st,logs⟩ := finish fork (sc.room ⟨wf,fp,lo,hi⟩) hv he p
  have code (x : Adr) : d.getCode x = b.getCode x := by
    rw [getCode_of_state st, afterSstore_getCode, afterSload_getCode]
  refine ⟨?_,code,(Manager.state st _).mpr mgr,?_⟩
  · funext j
    rw [sto_state st, sto_afterSstore, sto_afterSload,
      Nat.mod_eq_of_lt (put_lt (sto_lt ..) (by decide : 1 < 2^8) (by decide : 64 + 8 ≤ 256))]
    rfl
  · rw [logs, afterSstore_logs, afterSload_logs]

end Blanc.Lift.FlatSafeOwner.Config
