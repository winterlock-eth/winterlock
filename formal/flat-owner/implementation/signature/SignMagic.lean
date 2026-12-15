import FlatV.SignAbi

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

def magic (s : Sevm) := toU8 (be 32 (cdw s 0 / 2^224 * 2^224))

theorem emit_magic (space : Space M 32)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s 0 / 2^224 * 2^224) :: S) M G)
      t_0203_c177 (.done (.halted d))) : d.output = magic s := by
  obtain ⟨f,wf,fp,lo,hi⟩ := space
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  simp only [fp] at out
  onorm at out
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at out
  onorm at out
  have aligned : (cdw s 0 / 2^224 * 2^224) % 2^256 / 2^224 = cdw s 0 / 2^224 := by
    have := cdw_lt s 0
    omega
  have length : (2^256 + (32 + f) - f) % 2^256 = 32 := by omega
  simp only [Nat.reducePow] at aligned length
  rw [length,aligned,read_write_word (by mem_disch)] at out
  exact out

end Blanc.Lift.FlatSafeOwner.Sign
