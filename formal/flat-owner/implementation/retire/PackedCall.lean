import FlatV.PackedDecode
import FlatV.PackedInput

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {S : List B256}

private theorem rejected (yes : d.output = toU8 (be 32 1))
    (p : SFunc.RunCut prog s [] (St b S M G) t_005a_c1 (.done (.halted d))) : False := by
  ow at p
  obtain ⟨_,eq,out,_⟩ := ric_return p
  cases eq
  onorm at out
  have clear : ((M.write 0 (Nat.toB256 0).toBytes).read 0 32).1 = (Nat.toB256 0).toBytes :=
    Blanc.Mem.read_write_zero _ (by decide)
  rw [clear] at out
  rw [out] at yes
  exact (by decide : (Nat.toB256 0).toBytes ≠ toU8 (be 32 1)) yes

local macro "reject " p:ident yes:ident : tactic =>
  `(tactic| (
    ow at $p
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl $p
    exact (rejected $yes q).elim))

theorem called (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (span : 260 + cdw s 228 ≤ s.data.length)
    (yes : d.output = toU8 (be 32 1))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 0 :: (args s ++ S)) M G)
      t_0062_c6 (.done (.halted d))) :
    ∃ out, StaticAnswered s b (adapterDependency s.data) (adapterPacked s.data) out := by
  simp only [args,List.cons_append,List.nil_append] at p
  ow at p
  obr p with shape
  · reject p yes
  ow at p
  obr p with len
  · reject p yes
  onorm at len
  have length : cdw s 228 = 4660 := by omega
  obtain ⟨dep,input⟩ := packed_input wf span length
  ow at p
  ocall p with u flag out post size answered code
  ow at p
  obr p with ok
  · reject p yes
  have result := answered (post.flag.resolve_left ok)
  onorm at result
  rw [← dep,← input]
  exact ⟨out,result⟩

end Blanc.Lift.LeanSphincsProfile
#print axioms Blanc.Lift.LeanSphincsProfile.called
