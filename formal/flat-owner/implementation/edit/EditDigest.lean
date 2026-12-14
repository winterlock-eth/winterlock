import FlatV.EditDigestEncoding
import FlatV.EditDomain

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

private theorem digest_body {head role x y z : B256}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (room : Room M f (352+(160+(3*320+(192+n)))))
    (p : SFunc.RunCut prog s [] (St b (head :: z :: Nat.toB256 (cdw s 4) :: role :: Nat.toB256 4797 ::
      Nat.toB256 0 :: x :: y :: z :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_12aa_c102 (.done (.returned d))) : Space d.memory n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 144) (by decide) rfl p
  obtain ⟨_,_,rfl,⟨wf',fp',_,_⟩⟩ := digestEncoding (M := (M.read 64 32).2) (f := f) (n := 160+(3*320+(192+n))) (run := a)
    ⟨by mem_disch,fp,lo,hi⟩
  ow at p
  okec at p
  ow at p
  obtain ⟨u,Y,_,_,len,⟨_,dom⟩,p⟩ := skip (k := 95) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  rw [St.memory]
  onorm at dom
  rw [fp'] at dom
  onorm at dom
  refine domain_space fork signer ?_ dom
  refine ⟨f+352,by mem_disch,?_,by omega,by omega⟩
  mem_simp

private theorem digest_head {role x y z : B256}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (room : Room M f (192+(352+(160+(3*320+(192+n))))))
    (p : SFunc.RunCut prog s [] (St b (role :: Nat.toB256 4797 :: Nat.toB256 0 :: x :: y :: z ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_121f_c18 (.done (.returned d))) : Space d.memory n := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  rw [fp] at p
  onorm at p
  mem_simp at p
  onorm at p
  refine digest_body (f := f+192) fork signer ?_ p
  refine ⟨by mem_disch,?_,by omega,by omega⟩
  mem_simp

/-- Two group heads, ABI body, domain, issuer lookup and signed statement. -/
def editDigestSpace := 192 + 352 + 160 + 3*320 + 192

theorem edit_digest_space {x y z : B256}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (space : Space M (editDigestSpace+n))
    (run : SFunc.Run prog s (St b (x :: y :: z :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_120c_c59 (.returned d)) : Space d.memory n := by
  obtain ⟨_,room⟩ := space
  rw [show editDigestSpace+n = 192+(352+(160+(3*320+(192+n)))) by unfold editDigestSpace; omega] at room
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨_,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at p
    exact digest_head fork signer room p
  walk 2 at p
  onorm at p
  exact digest_head fork signer room p

end Blanc.Lift.FlatSafeOwner.Edit
