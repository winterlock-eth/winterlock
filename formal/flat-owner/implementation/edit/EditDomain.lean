import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

/-- Space for the shared domain hash, the issuer lookup and the signed statement. -/
theorem domain_space {s : Sevm} {b d : Devm} {M : Mem} {G n : Nat} {S : List B256} {body role tag : B256}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (space : Space M (160+(3*320+(192+n))))
    (run : SFunc.Run prog s (St b (body :: Nat.toB256 (cdw s 4) :: role :: tag :: S) M G)
      t_172f_c95 (.returned d)) : Space d.memory n := by
  obtain ⟨_,room⟩ := space
  rw [← toB256_toNat body, ← toB256_toNat role] at run
  obtain ⟨_,_,r,_,p⟩ := hashDomain room fork run.cut
  rw [show 3*320+(192+n) = 320+(320+(320+(192+n))) by omega] at r
  exact (digestFinish fork signer r p).2.1

end Blanc.Lift.FlatSafeOwner.Edit
