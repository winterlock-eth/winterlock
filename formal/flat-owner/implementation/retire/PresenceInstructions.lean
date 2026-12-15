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

end Blanc.Lift.FlatSafeOwner
