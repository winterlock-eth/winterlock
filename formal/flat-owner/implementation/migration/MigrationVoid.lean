import FlatV.MigrationReturned

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm}

/-- `dispatch` with the error and output fields: the selector dispatch, the decoder
and the call into the body (entry 107) leave them as the run starts and ends them. -/
theorem dispatchExit (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.error = b.error ∧ b'.output = b.output ∧ d.error = raw.error ∧ d.output = raw.output ∧
      SFunc.Run prog s (St b' (Nat.toB256 (cdw s 292) ::
        Nat.toB256 (configSigned s) :: Nat.toB256 (cdw s 228) :: Nat.toB256 36 ::
        Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0467_c107 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [selector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨bad,_,p⟩
    all_goals try (onorm at bad; omega)
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := cfgEnter (k := 106) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,_,_,_,_⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := cfgEnter (k := 107) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  exact ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,main⟩

end Blanc.Lift.FlatSafeOwner.Config

namespace Blanc.Lift.FlatSafeOwner.Live.Migration.MemberCall
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {x : MemberCall} {fuel : Nat}

/-- The decoder and STOP wrapper leave the helper's exit intact. A child
starts with empty output and no error, regardless of earlier calls. -/
theorem config_void (args : Entry x.inner x.start Config.selector fuel) : ReturnsVoid x := by
  intro d run
  obtain ⟨_,_,_,_,_,_,e0,o0,e1,o1,main⟩ :=
    Config.dispatchExit args.image args.fresh args.selector run
  have eq := helper_exit (k := 107) args.fork rfl main
  exact ⟨e1.trans (eq.1.symm.trans e0),o1.trans (eq.2.symm.trans o0)⟩

theorem edit_void (args : Entry x.inner x.start Edit.selector fuel) : ReturnsVoid x := by
  intro d run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e0,o0,e1,o1,_,_,_,_,_,_,_,main⟩ :=
    Edit.dispatchFull args.image args.fresh args.selector run
  have eq := helper_exit (k := 87) args.fork rfl main
  exact ⟨e1.trans (eq.1.symm.trans e0),o1.trans (eq.2.symm.trans o0)⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration.MemberCall
