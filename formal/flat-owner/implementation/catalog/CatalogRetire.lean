import FlatV.CatalogFinish
import FlatV.ConfigRetire
import FlatV.LiveRetireStore

/-! The retirement branch of `configure` (`enable` false), forward: the
status word of the target gets its retirement byte, then the common tail. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem mark {x : Nat} (hx : x < 2^256) :
    (18446744073709551616 |||
      (115792089237316195423570985008687907853269984665640564034753664269117193977855 &&& x)) =
      Config.put 64 8 x 1 := by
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
  unfold Config.put
  simp only [Nat.reducePow, Nat.reduceAdd]
  omega

theorem markWord {x : Nat} (hx : x < 2^256) :
    (Nat.toB256 18446744073709551616 |||
      Nat.toB256 (115792089237316195423570985008687907853269984665640564034753664269117193977855 &&& x)) =
      Nat.toB256 (Config.put 64 8 x 1) := by
  apply B256.toNat_inj
  rw [B256.toNat_or, toNat_toB256', toNat_toB256', toNat_toB256',
    Nat.mod_eq_of_lt (by decide : 18446744073709551616 < 2^256),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hx),
    Nat.mod_eq_of_lt (Config.put_lt hx (by decide : 1 < 2^8) (by decide : 64 + 8 ≤ 256)), mark hx]

/-- From the branch on `enable` (false): the retirement byte of the target's
status word, then the continuation at the common tail. -/
theorem retire {f L : Nat} {P : Outcome → Prop}
    (fork : CoveredFork s.benvStat.fork) (hstatic : s.isStatic = false)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 2)
    (gas : 30000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ u m g, sto u s.currentTarget = Config.wrRetire (Config.targetId s) (sto b s.currentTarget) →
      (∀ x, u.getCode x = b.getCode x) → After L M m →
      G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 30000 →
      Reaches prog s (St u (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) m g) t_0635_c5 P) :
    Reaches prog s (St b (Nat.toB256 (Config.targetId s) :: bodyStack s tag S) M G) t_05f6_c107 P := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have hid : Config.targetId s < 2^256 := Config.targetId_lt s
  unfold bodyStack t_05f6_c107
  fpay 19
  swalk 4
  wr (0)
  have v0 := vk
  fpay 16
  swalk 2
  wr (32)
  carry v0 0
  have v32 : mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 61
  swalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  swalk 1
  sl
  rw [getStorVal_eq_sto]
  fpay 25
  swalk 5
  refine Reaches.second_eq'
    (y := Nat.toB256 (Config.put 64 8 (sto b s.currentTarget (mapSlot (Config.targetId s) 5)) 1)) ?_ ?_
  · onorm
    exact markWord (sto_lt ..)
  refine Reaches.sstore fork hstatic (by omega) fun g5 _ _ => ?_
  refine k _ _ _ ?_ ?_ (After.of wf al (by omega) fp (by omega) (by omega) hM hLb) (by omega)
  · funext j
    rw [sto_afterSstore, sto_afterSload,
      Nat.mod_eq_of_lt (Config.put_lt (sto_lt ..) (by decide : 1 < 2^8) (by decide : 64 + 8 ≤ 256))]
    rfl
  · intro x
    simp only [afterSstore_getCode, afterSload_getCode]

end Blanc.Lift.FlatSafeOwner.Live.Catalog
