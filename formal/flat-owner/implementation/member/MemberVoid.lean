import FlatV.MemberRelay
import FlatV.MigrationVoid
import FlatV.ResetFront

/-! The four mutations return no data. Each selector's dispatch decodes the arguments, calls
the method's body and stops; the body's helpers return to their caller without touching the
output or the error field (`Migration.helper_exit`). So a successful run of `retireGroup`,
`configure`, `edit` or `reset` in the delegated frame ends with empty output, and the proxy's
copy back costs the least (`void_relay`). Configure and edit reuse `Config.dispatchExit` and
`Edit.dispatchFull`. Retire and reset follow their `dispatch` walks with the exit fields. -/

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `dispatch` of `retireGroup` with the error and output fields. -/
theorem retireDispatchExit {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b) (sel : cdw s 0 / 2^224 = retireSelector) (run : Exec 0 s b (.ok d)) :
    ∃ b' S M g raw, b'.error = b.error ∧ b'.output = b.output ∧ d.error = raw.error ∧
      d.output = raw.output ∧ SFunc.Run prog s (St b' S M g) t_0d47_c93 (.returned raw) := by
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
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨bad,_,p⟩
    all_goals try (onorm at bad; omega)
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := enter (k := 92) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,_,_,_,_⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := enter (k := 93) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  exact ⟨_,_,_,g,raw,rfl,rfl,rfl,rfl,main⟩

end Blanc.Lift.FlatSafeOwner

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- `dispatch` of `reset` with the error and output fields. -/
theorem dispatchExit {s : Sevm} {b d : Devm} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' S M g raw, b'.error = b.error ∧ b'.output = b.output ∧ d.error = raw.error ∧
      d.output = raw.output ∧ SFunc.Run prog s (St b' S M g) t_0682_c109 (.returned raw) := by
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
  swap
  · onorm at first
    omega
  ow at p
  obrto p with second
  · onorm at second
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := Edit.call (k := 108) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,_,_,_⟩ := decode dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := Edit.call (k := 109) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  exact ⟨_,_,_,g,raw,rfl,rfl,rfl,rfl,main⟩

end Blanc.Lift.FlatSafeOwner.Reset

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatProxy Migration MemberCall
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {x : MemberCall} {raw : Devm}

/-- A successful `retireGroup` run in the delegated frame returns no data. -/
theorem retire_empty (fork : CoveredFork x.s.benvStat.fork) (sel : cdw x.s 0 / 2^224 = retireSelector) :
    ∀ d, Exec 0 x.inner x.start (.ok d) → d.output = [] := by
  intro d run
  obtain ⟨_, _, _, _, _, -, o0, -, o1, main⟩ :=
    retireDispatchExit (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ sel run
  exact o1.trans ((helper_exit (s := x.inner) (k := 93) fork rfl main).2.symm.trans o0)

/-- A successful `configure` run in the delegated frame returns no data. -/
theorem config_empty (fork : CoveredFork x.s.benvStat.fork) (sel : cdw x.s 0 / 2^224 = Config.selector) :
    ∀ d, Exec 0 x.inner x.start (.ok d) → d.output = [] := by
  intro d run
  obtain ⟨_, _, _, _, _, _, -, o0, -, o1, main⟩ :=
    Config.dispatchExit (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ sel run
  exact o1.trans ((helper_exit (s := x.inner) (k := 107) fork rfl main).2.symm.trans o0)

/-- A successful `edit` run in the delegated frame returns no data. -/
theorem edit_empty (fork : CoveredFork x.s.benvStat.fork) (sel : cdw x.s 0 / 2^224 = Edit.selector) :
    ∀ d, Exec 0 x.inner x.start (.ok d) → d.output = [] := by
  intro d run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, o0, -, o1, _, _, _, _, _, _, _, main⟩ :=
    Edit.dispatchFull (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ sel run
  exact o1.trans ((helper_exit (s := x.inner) (k := 87) fork rfl main).2.symm.trans o0)

/-- A successful `reset` run in the delegated frame returns no data. -/
theorem reset_empty (fork : CoveredFork x.s.benvStat.fork) (sel : cdw x.s 0 / 2^224 = Reset.selector) :
    ∀ d, Exec 0 x.inner x.start (.ok d) → d.output = [] := by
  intro d run
  obtain ⟨_, _, _, _, _, -, o0, -, o1, main⟩ :=
    Reset.dispatchExit (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ sel run
  exact o1.trans ((helper_exit (s := x.inner) (k := 109) fork rfl main).2.symm.trans o0)

/-- The calldata bound every mutation's shape carries, on the member's call. -/
theorem data_bound (size : x.inner.data.length < 2^64) : x.s.data.length < 2^256 :=
  Nat.lt_trans size (by decide)

/-- `relay` for a method that returns no data: a successful implementation run in the
delegated frame, given the gas `memberGas` forwards, is the member's unique successful run with
the same world state, the child's logs appended, empty output and no error. -/
theorem void_relay {fuel : Nat} (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork)
    (bound : x.s.data.length < 2^256) (gas : memberGas x.s x.b fuel 0 ≤ x.b.gasLeft)
    (empty : ∀ d, Exec 0 x.inner x.start (.ok d) → d.output = []) (run : Exec 0 x.inner x.start (.ok raw)) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.state = raw.state ∧
      post.logs = x.b.logs ++ raw.logs ∧ post.output = [] ∧ post.error = none ∧
      ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨paid, -, -, after⟩ := memberGas_funds ok gas
  have e := empty raw run
  obtain ⟨post, exec, o, st, err, logs, unique⟩ :=
    relay ok fork bound paid run (by rw [e]; decide) (by rw [e]; exact after)
  exact ⟨post, exec, st, logs, o.trans e, err, unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Member
