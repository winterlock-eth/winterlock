import FlatV.RetireDecode
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

def retireSelector : Nat := 0xeb616328

theorem dispatch {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b) (fork : CoveredFork s.benvStat.fork)
    (sel : cdw s 0 / 2^224 = retireSelector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g len ptr t rest raw,
      b'.getStor = b.getStor ∧ d.getStor = raw.getStor ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^64 ∧ cdw s 100 < 2^128 ∧
      SFunc.Run prog s (St b' (Nat.toB256 (cdw s 100) :: len :: ptr :: Nat.toB256 (cdw s 36) ::
        Nat.toB256 (cdw s 4) :: t :: rest) b'.memory g) t_109a_c57 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [retireSelector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
    swap
    · onorm at bad
      omega
  ow at p
  obrto p with first
  swap
  · onorm at first
    omega
  ow at p
  obrto p with second
  · onorm at second
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := enter (k := 56) (by decide) rfl p
  onorm at dec
  obtain ⟨b',_,len,ptr,hs,rfl,h1,h2,h3⟩ := decode fork dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := enter (k := 57) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  exact ⟨b',g,len,ptr,_,_,raw,hs,rfl,h1,h2,h3,main⟩

end Blanc.Lift.FlatSafeOwner
