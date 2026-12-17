import Blanc.Lift.CodeSizeWalk
import Blanc.Lift.InvWalkOps

/-! `EXTCODECOPY`, inverted with its exact memory image and account warming.
The lifter accepts the instruction through the patched stack rule
(notes/base-blanc-extcodecopy.patch); this is its semantic counterpart. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift
set_option autoImplicit false

theorem ri_extcodecopy {sevm : Sevm} {b d : Devm} {S : List B256} {M : Mem} {G : Nat}
    {x di ci sz : B256} (hfork : CoveredFork sevm.benvStat.fork)
    (h : Ninst.Run sevm (St b (x :: di :: ci :: sz :: S) M G) (.reg .extcodecopy) d) :
    ∃ G', d = St (temporalAccountAccessBase b x.toAdr) S
      (M.write di.toNat ((b.getCode x.toAdr).sliceD ci.toNat sz.toNat (Linst.toUInt8 .stop))) G' := by
  rcases of_run_reg h with ⟨pc, run⟩
  simp only [Rinst.run, Rinst.runCore,
    Devm.balReadAccount_of_bal_none hfork.rules_bal_none] at run
  rw [BenvStat.gas_eq_prague_of_covered hfork] at run
  simp only [hfork.rules_access, pragueRules_gas_codeReadSurcharge, Nat.add_zero] at run
  rw [show (St b (x :: di :: ci :: sz :: S) M G).popToAdr =
    .ok (x.toAdr, St b (di :: ci :: sz :: S) M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b (di :: ci :: sz :: S) M G).popToNat = .ok (di.toNat, St b (ci :: sz :: S) M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b (ci :: sz :: S) M G).popToNat = .ok (ci.toNat, St b (sz :: S) M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b (sz :: S) M G).popToNat = .ok (sz.toNat, St b S M G) from rfl] at run
  simp only [Except.bind_ok] at run
  rw [show (St b S M G).accessedAddresses = b.accessedAddresses from rfl] at run
  by_cases hw : x.toAdr ∈ b.accessedAddresses
  · simp only [hw, ite_true] at run
    rcases Except.bind_eq_ok run with ⟨s1, h1, h2⟩
    injection h2 with e2
    subst e2
    have e1 := Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas h1)
    rw [e1]
    refine ⟨s1.gasLeft, ?_⟩
    simp only [temporalAccountAccessBase, hw, ite_true]
    rfl
  · simp only [hw, ite_false] at run
    rcases Except.bind_eq_ok run with ⟨s1, h1, h2⟩
    injection h2 with e2
    subst e2
    have e1 := Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas h1)
    rw [e1]
    refine ⟨s1.gasLeft, ?_⟩
    simp only [temporalAccountAccessBase, hw, ite_false]
    rfl

end Blanc.Lift.FlatSafeOwner
