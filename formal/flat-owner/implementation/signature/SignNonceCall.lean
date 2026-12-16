import FlatV.SignNonceRead
import FlatV.SignDomain

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The Solidity decoder accepts trailing data. Only the first word of
the successful nonce() response is compared with the signed nonce. -/
def NonceReply (s : Sevm) (b : Devm) :=
  ∃ out : Bytes, StaticAnswered s b s.caller [0xaf,0xfe,0xd0,0xe0] out ∧
    32 ≤ out.length ∧ Bytes.toB256 (out.take 32) = Nat.toB256 (nonce s + 1)

theorem nonceCall (fork : CoveredFork s.benvStat.fork) (room : Room M 738 1000000)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (nonce s+1) :: Nat.toB256 (nonce s) :: S) M G)
      t_152d_c126 (.done (.returned d))) :
    NonceReply s b ∧ ∃ u m gas, u.getStor = b.getStor ∧ CodeKept b u ∧ Space m 100000 ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 (nonce s) :: S) m gas) t_15d1_c25 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hc : s.caller.toB256 = Nat.toB256 (account s) := (toB256_toNat _).symm
  ow at p
  rw [hc] at p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  have small := account_lt s
  have wide : account s < 2^256 := by omega
  simp only [Nat.reducePow] at wide small
  simp only [fp,Nat.mod_eq_of_lt wide,Nat.and_comm 1461501637330902918203684832716283019655932542975, and_160] at p
  onorm at p
  ocall p with u success out post bound answered code
  ow at p
  obr p with good
  have yes := answered (post.flag.resolve_left (eqCheck_eq_zero (eqCheck_ne_zero good)))
  have st : u.getStor = b.getStor := funext post.stor
  onorm at p
  obtain ⟨minLen,word,m,gas,left,p⟩ := nonceRead (out := out) (by
    refine ⟨by mem_disch,?_,lo,hi⟩
    mem_simp
    exact fp) bound post.returnData p
  refine ⟨⟨out,?_,minLen,word⟩,u,m,gas,st,code,left,p⟩
  onorm at yes
  mem_simp at yes
  rw [← hc,toAdr_toB256,
    show (Nat.toB256 0xaffed0e000000000000000000000000000000000000000000000000000000000).toBytes.sliceD 0 4 0 =
      [0xaf,0xfe,0xd0,0xe0] from by decide +kernel] at yes
  exact yes

end Blanc.Lift.FlatSafeOwner.Sign
