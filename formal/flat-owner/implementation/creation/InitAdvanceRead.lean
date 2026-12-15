import FlatV.InitCalls
import FlatV.InitHeadEncoding

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner _root_.Blanc.Lift.FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

theorem advance_read {dest : Nat} {fields : Nat → Nat} {ptr : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (576+n))
    (ht : dest < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) M G) t_0829_c18 (.returned d)) :
    let w := sto b s.currentTarget
    ∃ c m gas, sto c s.currentTarget = w ∧ Room m (f+96) (384+(96+n)) ∧ Keeps M m f ∧
      kec (m.read (f+96+32) 352).1 = installHash dest fields w ∧
      SFunc.RunCut cert.prog s [] (St c (Nat.toB256 (384+(f+96)) :: Nat.toB256 (installHead dest w) ::
        Nat.toB256 f :: Nat.toB256 ptr :: Nat.toB256 (dest) :: tag :: S) m gas)
          t_08bc_c18 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  have hS := fork.shanghaiOnwards
  ow at p
  okec at p
  ow at p
  okec at p
  ow at p
  onorm at p
  simp only [fp,scratch,mask64,List.set] at p
  onorm at p
  mem_simp at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := Member.call (k := 20) (by decide) rfl p
  have cut (x : Nat) : x % 2^256 % 2^64 = x % 2^64 := by omega
  simp only [Nat.reducePow] at cut
  simp only [cut] at a
  have enc := Member.headEncoding (f := f+96) (n := 96+n) (ptr := ptr) (sto b s.currentTarget) ht (by omega)
    (fits := fits) (run := a)
  have result := enc (by refine key.transport ?_ lower outside; intro i l u; unfold mword; mem_simp)
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  obtain ⟨_,_,rfl,r,k,hash⟩ := result
  refine ⟨_,_,_,?_,r,Keeps.thenKeep ?_ k (by omega),hash,p⟩
  · funext slot
    simp only [sto_afterSload]
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
