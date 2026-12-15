import FlatV.HookConfig
import FlatV.HookWalk
import FlatV.PresenceInstructions

namespace Blanc.Lift.FlatTransactionGuard.Hook
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G nonce owner base len : Nat}
    {flag : B256} {S : List B256}

private theorem pinGate
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_08fe_c8 (.done (.returned d))) :
    flag = 0 := by
  ow at p
  obr p with good
  exact eqCheck_ne_zero good

theorem codePin (small : owner < 2^160) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.Run prog s (St b (Nat.toB256 nonce :: Nat.toB256 len :: Nat.toB256 base ::
      Nat.toB256 owner :: S) M G) t_08a3_c36 (.returned d)) :
    CodeMatches b (Nat.toB256 owner).toAdr (Nat.toB256 ownerRuntime) ∧
    ∃ (u : Devm) (g : Nat), u.state = b.state ∧ SFunc.RunCut prog s []
      (St u (Nat.toB256 nonce :: Nat.toB256 len :: Nat.toB256 base :: Nat.toB256 owner :: S) M g)
      t_0935_c8 (.done (.returned d)) := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,state,rfl⟩ := hash_step step
  ow at p
  obrto p with pass
  swap
  · exact (pass (pinGate p)).elim
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_extcodesize fork step
  ow at p
  obr p with good
  have size := eqCheck_eq_zero (eqCheck_ne_zero good)
  have hash := eqCheck_ne_zero (eqCheck_eq_zero pass)
  onorm at hash size
  simp only [Nat.reducePow] at small
  simp only [Nat.and_comm 1461501637330902918203684832716283019655932542975, and_160,
    Nat.reducePow,Nat.mod_eq_of_lt small] at hash
  simp only [Devm.getCode,Devm.getAcct,state] at size
  refine ⟨code_matches ?_ hash,_,_,(temporalAccountAccessBase_state ..).trans state,p⟩
  onorm
  exact size

end Blanc.Lift.FlatTransactionGuard.Hook
