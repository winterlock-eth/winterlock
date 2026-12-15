import FlatV.ConfigProfile
import FlatV.EditPack

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G slot n : Nat} {tag : B256} {S : List B256}

/-- The two addresses retain their high 96 bits. The one-time flag occupies
one byte. Storage keys wrap modulo the EVM word size. -/
def wrProfile (s : Sevm) (slot : Nat) (w : Nat → Nat) (j : Nat) : Nat :=
  if j % 2^256 = (slot+5) % 2^256 then put 0 8 (w (slot+5)) (cdw s 196)
  else if j % 2^256 = (slot+4) % 2^256 then cdw s 164
  else if j % 2^256 = (slot+3) % 2^256 then cdw s 132
  else if j % 2^256 = (slot+2) % 2^256 then put 0 160 (w (slot+2)) (cdw s 100)
  else if j % 2^256 = (slot+1) % 2^256 then cdw s 68
  else if j % 2^256 = slot % 2^256 then put 0 160 (w slot) (cdw s 36)
  else w j

theorem packLow {x v bits mask : Nat}
    (hx : x < 2^256) (hv : v < 2^bits) (h : bits ≤ 256)
    (clr : mask = (2^(256-bits)-1)*2^bits) :
    (Nat.toB256 v ||| Nat.toB256 (mask &&& x)) = Nat.toB256 (put 0 bits x v) := by
  have above : x / 2^bits < 2^(256-bits) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.pow_sub_mul_pow _ h]
    exact hx
  have word := hv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have old : mask &&& x < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right hx
  apply B256.toNat_inj
  rw [B256.toNat_or,toNat_toB256',toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt word,
    Nat.mod_eq_of_lt old,Nat.mod_eq_of_lt (put_lt hx hv (by omega : 0+bits ≤ 256)),
    clr,Nat.and_comm,and_mask,Nat.mod_eq_of_lt above,Nat.or_comm,Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt hv]
  simp only [put,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.mod_one,Nat.add_zero]

private theorem sameSlot (k i j : Nat) (a : i < 6) (b : j < 6) :
    (k+i) % 2^256 = (k+j) % 2^256 ↔ i = j := by omega

private theorem slotZero (k i : Nat) (a : i < 6) :
    (k+i) % 2^256 = k % 2^256 ↔ i = 0 := sameSlot k i 0 a (by decide)

theorem writeProfile (fork : CoveredFork s.benvStat.fork) (space : Space M n)
    (run : SFunc.Run prog s (St b (Nat.toB256 slot :: Nat.toB256 36 :: tag :: S) M G)
      t_3002_c88 (.returned d)) :
    d.stack = S ∧ Space d.memory n ∧ sto d s.currentTarget = wrProfile s slot (sto b s.currentTarget) ∧
      cdw s 36 < 2^160 ∧ cdw s 100 < 2^160 ∧ cdw s 196 ≤ 1 := by
  have hS := fork.shanghaiOnwards
  have p := run.cut
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 132) (by decide) rfl p
  obtain ⟨_,rfl,adapter⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 132) (by decide) rfl p
  obtain ⟨_,rfl,dep⟩ := arg160 a (cdw_lt ..)
  ow at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 119) (by decide) rfl p
  obtain ⟨_,rfl,bit⟩ := boolArg a (cdw_lt ..)
  ow at p
  obtain ⟨_,last⟩ := ric_ret p
  onorm at last
  have mask160 : 115792089237316195423570985007226406215939081747436879206741300988257197096960 =
      (2^(256-160)-1)*2^160 := by decide
  simp only [packLow (sto_lt ..) adapter (by decide) mask160,
    packLow (sto_lt ..) dep (by decide) mask160] at last
  have maskByte : 115792089237316195423570985008687907853269984665640564039457584007913129639680 =
      (2^(256-8)-1)*2^8 := by decide
  have bool : (if ¬cdw s 196 = 0 then 1 else 0) = cdw s 196 := by split <;> omega
  have small : cdw s 196 < 2^8 := by omega
  rw [bool,mask8,Nat.mod_eq_of_lt (by omega : cdw s 196 < 256),B256.or_comm] at last
  simp only [packLow (sto_lt ..) small (by decide) maskByte] at last
  cases last
  refine ⟨rfl,space,?_,adapter,dep,bit⟩
  funext j
  simp (disch := decide) only [wrProfile,sto_St,sto_afterSstore,sto_afterSload,
    sameSlot,slotZero,Nat.reduceEqDiff,↓reduceIte,Nat.mod_eq_of_lt (cdw_lt ..),
    Nat.mod_eq_of_lt (put_lt (sto_lt ..) adapter (by decide : 0+160 ≤ 256)),
    Nat.mod_eq_of_lt (put_lt (sto_lt ..) dep (by decide : 0+160 ≤ 256)),
    Nat.mod_eq_of_lt (put_lt (sto_lt ..) small (by decide : 0+8 ≤ 256))]

end Blanc.Lift.FlatSafeOwner.Config
