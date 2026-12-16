import FlatV.InitCalls
import FlatV.PresenceInstructions

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem codesize {s : Sevm} {b d : Devm} {M : Mem} {S : List B256} {G : Nat}
    (h : Ninst.Run s (St b S M G) (.reg .codesize) d) :
    ∃ g, d = St b (s.code.size.toB256 :: S) M g := by
  have hp := of_run_codesize h
  have hs : d.stack = s.code.size.toB256 :: S := by
    simpa only [Stack.Push,Split,St.stack,List.cons_append,List.nil_append] using hp.stack
  have eq := St.of_stackRel hp
  rw [hs] at eq
  exact ⟨_,eq⟩

/-- The selected creation bytes are the code and exactly two ABI words.
CODESIZE and CODECOPY use that entire image. -/
theorem dispatch {s : Sevm} {b d : Devm} {pk : Nat}
    (image : s.code = creation (args pk)) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d)) :
    ∃ u gas, SFunc.Run prog s (St b [Nat.toB256 128,Nat.toB256 192,Nat.toB256 46]
      (buf (args pk)) gas) t_09c0_c11 (.returned u) ∧
      SFunc.RunCut prog s [] u t_002e_c0 (.done (.halted d)) := by
  have size := (congrArg ByteArray.size image).trans (creation_size pk)
  have hS := fork.shanghaiOnwards
  obtain ⟨f,hf,h⟩ := member_init image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  change prog[0]? = some f at hf
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  ow at p
  obr p with hv
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := codesize step
  rw [size] at p
  onorm at p
  simp only [read_snd,read_write_word Mem.wf_empty] at p
  ow at p
  onorm at p
  have len : Nat.toB256 (2^256+64) = Nat.toB256 64 := by decide
  simp only [Nat.reducePow,Nat.reduceAdd] at len
  rw [len] at p
  obtain ⟨_,copy,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_codecopy copy
  ow at p
  onorm at p
  simp only [List.set] at p
  obtain ⟨_,u,dec,p⟩ := Member.call (k := 11) (by decide) rfl p
  rw [toB256_toU8_be,image,window] at dec
  exact ⟨u,_,dec,p⟩

end Blanc.Lift.Init.Member
