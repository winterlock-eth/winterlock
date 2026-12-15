import FlatV.InitCalls
import FlatV.EditRelay

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem relayDomain {f n : Nat} {hp : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+n))
    (p : SFunc.RunCut cert.prog s [] (St b (hp :: Nat.toB256 0 :: S) M G) t_04e8_c17 (.done (.returned d))) :
    ∃ m gas, Room m (f+160) n ∧ Keeps M m f ∧ SFunc.RunCut cert.prog s [] (St (afterSload s b (Nat.toB256 1))
      (Nat.toB256 (domainWord s (sto b s.currentTarget 1)) :: Nat.toB256 0 :: hp :: S)
      m gas) t_0551_c19 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  have sz := domainLength f
  simp only [Nat.reducePow] at sz
  simp only [sz,List.set] at p
  simp only [Nat.add_comm 32 f,Nat.add_comm 160 f] at p
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,read128,Nat.add_assoc,Nat.reduceAdd,
    ← toU8_append, kec_toU8, ← List.append_assoc] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
