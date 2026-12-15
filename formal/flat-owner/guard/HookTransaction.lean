import FlatV.HookSplit
import FlatV.BundleFields

namespace Blanc.Lift.FlatTransactionGuard.Hook.Envelope
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G nonce owner len pos : Nat}
    {flag : B256} {S : List B256}

private theorem transactionGate
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_0b01_c10 (.done (.returned d))) :
    flag = 0 := by
  ow at p
  obr p with good
  exact eqCheck_ne_zero good

def ready (s : Sevm) (nonce owner pos len : Nat) (tail : List B256) :=
  Nat.toB256 (len-(416+cdw s (pos+384))) :: Nat.toB256 (pos+(416+cdw s (pos+384))) ::
    Nat.toB256 (kind s pos) :: Nat.toB256 (row s pos) :: Nat.toB256 nonce ::
    Nat.toB256 len :: Nat.toB256 pos :: Nat.toB256 owner :: tail

/-- Only transaction lanes reach rowAt. The branch also checks the
envelope nonce against the old Safe nonce supplied by the outer loop. -/
theorem transaction (hp : pos < 2^67) (hs : len < 2^64) (hn : nonce < 2^256)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 nonce :: Nat.toB256 len ::
      Nat.toB256 pos :: Nat.toB256 owner :: S) M G) t_0abf_c9 (.done (.returned d))) :
    row s pos < 2^128 ∧ kind s pos ≤ 1 ∧ cdw s (pos+384) ≤ 32768 ∧
    416+cdw s (pos+384) ≤ len ∧ cdw s (pos+352) = nonce ∧
    ∃ gas, SFunc.RunCut prog s [] (St b (ready s nonce owner pos len S) M gas)
      t_0b38_c10 (.done (.returned d)) := by
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=43) (by decide) rfl p
  obtain ⟨_,rfl,small,lane,limit,fit⟩ := split hp hs a
  ow at p
  obrto p with kindOk
  swap
  · exact (kindOk (transactionGate p)).elim
  onorm at kindOk
  rw [mask8,Nat.mod_eq_of_lt (by omega : kind s pos < 256)] at kindOk
  have tx : kind s pos ≤ 1 := by omega
  have beginAt : start s pos = 416 := ite_eq_right (by omega)
  have size : proofLen s pos = cdw s (pos+384) := by rw [proofLen,beginAt]
  rw [size] at limit fit
  rw [beginAt] at fit
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=34) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := region (left:=352) (right:=384) (len:=len)
    (by omega) (by decide) (by decide) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k:=40) (by decide) rfl p
  obtain ⟨_,rfl⟩ := loadWord a
  ow at p
  obr p with good
  have ok := eqCheck_ne_zero good
  have signed := eqCheck_ne_zero (eqCheck_eq_zero ok)
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : pos+352 < 2^256)] at signed
  have word := cdw_lt s (pos+352)
  rw [beginAt,size] at p
  exact ⟨small,tx,limit,fit,toB256_eq_of_lt word hn signed,_,p⟩

end Blanc.Lift.FlatTransactionGuard.Hook.Envelope
