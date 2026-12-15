import FlatV.RetireGate
import FlatV.PresenceInstructions
import OwnerEvm.Fwd
import Blanc.Lift.CodeSizeWalk

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {x : B256}
    {fs : List SFunc} {f : SFunc} {o : Outcome}

private theorem paid (b : Devm) (S : List B256) (M : Mem) (G c : Nat) :
    chargeGas c (St b S M (G+c)) = .ok (St b S M G) := by
  rw [chargeGas_eq_ok (by rw [St.gasLeft]; omega), St.gasLeft, Nat.add_sub_cancel]
  rfl

/-- EXTCODEHASH charges the access cost, leaves the account warm and
pushes the stored code hash, including the empty-account zero case. -/
theorem rx_extcodehash (fork : CoveredFork s.benvStat.fork) (room : S.length < 1024)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr)
      (extHash b x.toAdr :: S) M G) f o) :
    SFunc.RunExact fs s (St b (x :: S) M (G+temporalAccountAccessCost b x.toAdr))
      (.next (.reg .extcodehash) f) o := by
  refine .next (Ninst.runCompiled_reg (by decide) ?_) tail
  have avail : s.benvStat.rules.op.extCodeHash = true :=
    fork.cases (motive := fun f => (Fork.ruleSet f).op.extCodeHash = true) rfl rfl rfl rfl
  simp only [Rinst.runCore,avail,ite_true,fork.rules_access,fork.rules_coldAccountAccess,
    Devm.balReadAccount_of_bal_none fork.rules_bal_none]
  rw [show (St b (x::S) M _).popToAdr =
    .ok (x.toAdr, St b S M (G+temporalAccountAccessCost b x.toAdr)) from rfl]
  simp only [Except.bind_ok,temporalAccountAccessCost,temporalAccountAccessBase]
  by_cases warm : x.toAdr ∈ b.accessedAddresses
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_true,paid,Except.bind_ok]
    rw [Devm.push_eq_ok (devm := St b S M G) room]
    rfl
  · simp only [show ∀ n, (St b S M n).accessedAddresses = b.accessedAddresses from fun _ => rfl,
      warm,ite_false]
    rw [show addAccessedAddress (St b S M (G+gasColdAccountAccess)) x.toAdr =
      St (addAccessedAddress b x.toAdr) S M (G+gasColdAccountAccess) from rfl,paid]
    simp only [Except.bind_ok]
    rw [Devm.push_eq_ok (devm := St (addAccessedAddress b x.toAdr) S M G) room]
    rfl

/-- The runtime probes EXTCODESIZE before EXTCODEHASH. On the second
probe the account is warm and there is no further state change. -/
theorem rx_hash_after_size (fork : CoveredFork s.benvStat.fork) (room : S.length < 1024)
    {hash : B256} (matchCode : CodeMatches b x.toAdr hash)
    (tail : SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr)
      (hash :: S) M G) f o) :
    SFunc.RunExact fs s (St (temporalAccountAccessBase b x.toAdr) (x :: S) M (G+100))
      (.next (.reg .extcodehash) f) o := by
  have warm : x.toAdr ∈ (temporalAccountAccessBase b x.toAdr).accessedAddresses := by
    unfold temporalAccountAccessBase
    split
    · assumption
    · simp [addAccessedAddress_accessedAddresses]
  have cost : temporalAccountAccessCost (temporalAccountAccessBase b x.toAdr) x.toAdr = 100 :=
    ite_eq_left warm
  have same : temporalAccountAccessBase (temporalAccountAccessBase b x.toAdr) x.toAdr =
      temporalAccountAccessBase b x.toAdr := ite_eq_left warm
  rw [← cost]
  refine rx_extcodehash fork room ?_
  rw [same,hash_warm]
  have eq : extHash b x.toAdr = hash := by
    unfold extHash
    rw [ite_eq_right (fun empty => matchCode.1 empty.1)]
    exact matchCode.2
  rw [eq]
  exact tail

end Blanc.Lift.FlatSafeOwner.Live
