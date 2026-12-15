import FlatV.PackedCall
import FlatV.AdapterRun

namespace Blanc.Lift.LeanSphincsProfile
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem lifted {s : Sevm} {b d : Devm} (image : s.code = code)
    (run : Exec 0 s b (.ok d)) : SProg.Run prog s b d := by
  have allowed : ∀ f ∈ prog, f.execsSatisfy Xinst.isStaticcall = true :=
    List.all_eq_true.mp (show prog.all (fun f => f.execsSatisfy Xinst.isStaticcall) = true by
      decide +kernel)
  refine (lift_sound_inM_staticcall (allowed := Xinst.isStaticcall)
    (Cert.checkedM_of_check cert_check) ⟨_, _, _, rfl, rfl, rfl, rfl⟩ image ?_
    allowed run).mono StepIn.toRun
  intro x admitted
  cases x <;> simp_all only [Xinst.isStaticcall, Bool.false_eq_true]

private theorem accepted {s : Sevm} {b d : Devm} (image : s.code = code)
    (fork : CoveredFork s.benvStat.fork) (fresh : Exec.FreshEntry s b)
    (pos : cdw s 196 = 224) (span : 260 + cdw s 228 ≤ s.data.length)
    (run : Exec 0 s b (.ok d)) (yes : d.output = toU8 (be 32 1)) :
    ∃ out, StaticAnswered s b (adapterDependency s.data) (adapterPacked s.data) out := by
  obtain ⟨f,hf,h⟩ := lifted image run
  rw [show prog[0]? = some t_0000_c0 from rfl] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  ow at p
  obr p with hv
  ow at p
  obr p with length
  ow at p
  obrto p with sel
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  obtain ⟨_,p⟩ := decoded pos p
  apply called fork _ span yes p
  onorm
  mem_disch

theorem forwards : ForwardsPacked code := by
  intro msg post profile key digest sig bound fork image _ _ data run yes
  have shape := canonical (s := initSevm msg) bound data
  exact accepted (s := initSevm msg) image fork ⟨rfl,rfl⟩ shape.1 shape.2 run yes

end Blanc.Lift.LeanSphincsProfile
#print axioms Blanc.Lift.LeanSphincsProfile.cert_check
#print axioms Blanc.Lift.LeanSphincsProfile.forwards
#eval IO.FS.writeBinFile "adapter.bin" Blanc.Lift.LeanSphincsProfile.code
