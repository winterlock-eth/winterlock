import FlatV.ViewRead
import FlatV.EditCalls
import FlatV.LiveDispatch

/-! Every successful call enters the function its selector names. The
selector tree is walked backwards as in `Routes.operation_paths`; each match
yields the entry that `Live.costs` lists for the selector, entered with the
free pointer stored (`startMem`). The one-word `uint128` decoder (entry 94)
backwards. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Live
set_option autoImplicit false
set_option maxHeartbeats 6000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The program entry `Live.costs` lists for a selector (0 for none). -/
def entryOf (n : Nat) : Nat :=
  match (selectors.zip costs).find? (fun p => p.1 = n) with
  | some (_, k, _) => k
  | none => 0

set_option hygiene false in
/-- One selector comparison: a match enters entry `k`, a mismatch goes on. -/
local macro "leafv " k:num n:num : tactic => `(tactic| all_goals (
  ow at path
  obrto path with matchSel
  swap
  · have e : cdw s 0 / 2^224 = $n := by
      onorm at matchSel
      omega
    exact ⟨$k, _, _, _, _, by rw [e]; decide, rfl, rfl, path⟩
  clear matchSel))

theorem entered (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d)) :
    ∃ k g S M G, entryOf (cdw s 0 / 2^224) = k ∧ prog[k]? = some g ∧ M = startMem ∧
      SFunc.RunCut prog s [] (St b S M G) g (.done (.halted d)) := by
  have hS : ShanghaiOnwards s.benvStat.fork := fork.shanghaiOnwards
  obtain ⟨f, hf, srun⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at srun
  have path := SFunc.Run.cut srun
  clear srun
  have hc0 := cdw_lt s 0
  ow at path
  obr path with hv
  ow at path
  obr path with length
  iterate 3
    all_goals
      ow at path
      rcases ric_branch path with ⟨_, _, path⟩ | ⟨_, _, path⟩
  · leafv 213 0xe0651b00
    leafv 214 0xe26e4cf9
    leafv 215 0xee13aa7a
    leafv 216 0xf61a85ee
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 217 0x6b2817f5
    leafv 218 0x721672d8
    leafv 219 0xa7e5b751
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 220 0x5fb551ea
    leafv 221 0x68fa8822
    leafv 222 0x6976cb67
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 223 0x4fcf8636
    leafv 224 0x5a7c04d6
    leafv 225 0x5bf341c1
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 226 0x264ce8ef
    leafv 227 0x32235cdf
    leafv 228 0x49dd8510
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 229 0x22468e48
    leafv 230 0x250cc8d6
    leafv 231 0x264cbc18
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 232 0x16f034f5
    leafv 233 0x195bdf67
    leafv 234 0x20c13b0b
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim
  · leafv 235 0x143e55e0
    leafv 236 0x14afb633
    leafv 237 0x1626ba7e
    all_goals exact (SFunc.RunCutP.false_of_noOk path (by decide)).elim

/-- Entry 94 on the first argument: the `uint128` check, else a revert. -/
theorem id_decode (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
    t_409e_c94 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 4) :: S) M g ∧ cdw s 4 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_, _, e, p⟩ := Edit.call (k := 160) (by decide) rfl p
  obtain ⟨g1, rfl, lt⟩ := arg128 e
  clear e
  ow at p
  obtain ⟨g, eq⟩ := ric_ret p
  cases eq
  exact ⟨g, rfl, lt⟩

end Blanc.Lift.FlatSafeOwner.Views
