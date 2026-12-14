import FlatV.D6Decode
import FlatV.D6Input
import FlatV.D6Call

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem dispatch {s : Sevm} {b d : Devm} {p : Profile} {key digest index height : Nat} {sig : Bytes}
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (canon : Canonical s p key digest index height sig)
    (run : Exec 0 s b (.ok d)) (out : d.output = toU8 (be 32 1)) :
    ∃ M g tag S u, Mem.Wf M ∧ mword M 64 = Nat.toB256 128 ∧ Good u ∧
      SFunc.Run prog s (St b (args s ++ tag :: S) M g) t_0081_c12 (.returned u) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  rw [show prog[0]? = some t_0000_c0 from rfl] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have q := SFunc.Run.cut h
  ow at q
  obr q with hv
  ow at q
  obr q with length
  ow at q
  obrto q with sel
  · onorm at sel
    have hs := canon.selector
    simp only [Nat.reducePow] at hs
    rw [hs] at sel
    exact (sel (by decide)).elim
  obtain ⟨_,_,a,c⟩ := decoded canon.offset q
  refine ⟨_,_,_,_,_,?_,?_,yes c out,a⟩
  · onorm
    mem_disch
  unfold mword
  onorm
  mem_simp
end Blanc.Lift.D6Profile
