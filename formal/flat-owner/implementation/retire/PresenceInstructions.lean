import OwnerEvm.Walk
import Blanc.Lift.Transfer
import Blanc.Lift.InvWalkWorld
import Blanc.Lift.CodeSizeWalk

/-! Account observations made by the two code opcodes. These refer to the
code stored at the address, before any call-time delegation resolution. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

def extHash (b : Devm) (addr : Adr) : B256 :=
  if (b.getAcct addr).Empty then 0
  else ByteArray.keccak 0 (b.getCode addr).size (b.getCode addr)

def CodeMatches (b : Devm) (addr : Adr) (hash : B256) : Prop :=
  (b.getCode addr).size ≠ 0 ∧ ByteArray.keccak 0 (b.getCode addr).size (b.getCode addr) = hash

theorem code_matches {addr : Adr} {hash : B256}
    (size : Nat.toB256 (b.getCode addr).size ≠ 0) (h : extHash b addr = hash) :
    CodeMatches b addr hash := by
  have ne : (b.getCode addr).size ≠ 0 := by
    intro eq
    apply size
    rw [eq]
    rfl
  unfold extHash at h
  rw [ite_eq_right (fun empty => ne empty.1)] at h
  exact ⟨ne,h⟩

theorem code_transport {a : Devm} {addr : Adr} {hash : B256}
    (state : a.state = b.state) (h : CodeMatches a addr hash) : CodeMatches b addr hash := by
  simpa only [CodeMatches,Devm.getCode,Devm.getAcct,state] using h

theorem hash_step {x : B256}
    (step : Ninst.Run s (St b (x :: S) M G) (.reg .extcodehash) d) :
    ∃ a gas, a.state = b.state ∧ d = St a (extHash b x.toAdr :: S) M gas := by
  obtain ⟨stack,memory⟩ := run_extcodehash_val (St.stack ..) step
  obtain ⟨_,run⟩ := of_run_reg step
  exact ⟨d,d.gasLeft,(Rinst.preserves_state (by decide) (by decide) run).symm, St.self stack memory⟩

theorem hash_warm (b : Devm) (a addr : Adr) :
    extHash (temporalAccountAccessBase b a) addr = extHash b addr := by
  unfold extHash Devm.getCode Devm.getAcct
  rw [temporalAccountAccessBase_state]

theorem getCode_warm (b : Devm) (a x : Adr) :
    (temporalAccountAccessBase b a).getCode x = b.getCode x := by
  unfold Devm.getCode Devm.getAcct
  rw [temporalAccountAccessBase_state]

theorem extHash_state {a : Devm} (h : a.state = b.state) (addr : Adr) :
    extHash a addr = extHash b addr := by
  unfold extHash Devm.getCode Devm.getAcct
  rw [h]

/-- The byte `extcodecopy(account, 0, 0, 1)` copies: the first byte of the
code, or zero for empty code. -/
def codeHead (code : ByteArray) : UInt8 := (code.sliceD 0 1 (Linst.toUInt8 .stop)).headD 0

theorem codeHead_slice (code : ByteArray) :
    code.sliceD 0 1 (Linst.toUInt8 .stop) = [codeHead code] := by
  have len := ByteArray.length_sliceD code 0 1 (Linst.toUInt8 .stop)
  unfold codeHead
  generalize code.sliceD 0 1 (Linst.toUInt8 .stop) = l at len ⊢
  match l, len with
  | [x], _ => rfl

/-- `Profiles._plain(account)`: the account has code (EXTCODESIZE, modulo 2²⁵⁶
as the word it pushes) and that code does not begin with 0xef, so it is not an
EIP-7702 delegation designator (0xef0100 ‖ target). -/
def Plain (b : Devm) (addr : Adr) : Prop :=
  (b.getCode addr).size % 2^256 ≠ 0 ∧ codeHead (b.getCode addr) ≠ 0xef

instance (b : Devm) (addr : Adr) : Decidable (Plain b addr) := by
  unfold Plain; infer_instance

theorem plain_state {a : Devm} (h : a.state = b.state) (addr : Adr) :
    Plain a addr ↔ Plain b addr := by
  unfold Plain Devm.getCode Devm.getAcct
  rw [h]

/-- Code that `_plain` accepts is not a delegation designator, so a call to the
account runs this very code. -/
theorem plain_direct {addr : Adr} (h : Plain b addr) :
    getDelegatedCodeAddress (b.getCode addr) = none := by
  unfold getDelegatedCodeAddress
  refine ite_eq_right ?_
  rintro ⟨_,marker⟩
  apply h.2
  have size : 0 < (b.getCode addr).size := by
    have := h.1
    omega
  unfold codeHead
  unfold ByteArray.sliceD at marker ⊢
  simp only [size, dite_true] at marker ⊢
  unfold eoaDelegationMarker at marker
  have := (List.cons.inj marker).1
  simp only [List.headD_cons]
  exact this

/-- `_plain` and the hash test together give the code of the expected hash. -/
theorem plain_matches {addr : Adr} {hash : B256}
    (plain : Plain b addr) (h : extHash b addr = hash) : CodeMatches b addr hash := by
  have ne : (b.getCode addr).size ≠ 0 := by
    have := plain.1
    omega
  unfold extHash at h
  rw [ite_eq_right (fun empty => ne empty.1)] at h
  exact ⟨ne,h⟩

end Blanc.Lift.FlatSafeOwner
