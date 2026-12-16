import FlatV.Retire
import FlatV.EnrollmentDecode
import FlatV.PresenceEnvironment

/-! Call lists for `configure` (entry 107): the body, its decoder (106), the
profile copy (117), `Profiles.id` (183), `configureDigest` (85) and `_keep`
(118), closed under references and free of halting terminals. The helpers
other than the body and its two joins 4 and 5 cannot emit logs. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def calls : List Nat :=
  [2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 18, 24, 27, 28, 29, 30, 32, 33, 61, 62, 63, 64, 65, 66, 67,
    68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 83, 85, 88, 100, 106, 107, 112, 113, 117, 118, 119, 121,
    122, 128, 130, 131, 135, 138, 139, 140, 141, 142, 143, 147, 148, 149, 151, 153, 154, 155, 156,
    157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 168, 174, 177, 178, 180, 181, 183, 185, 186,
    192, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 210, 211, 212]

private theorem returns : NoHaltSet prog calls = true := by decide +kernel

/-- A call from a configure path returns (no callee in the list can halt). -/
theorem cfgEnter {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd : B256} {f g : SFunc} {r : Seg} (mem : k ∈ calls) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  have ok := List.all_eq_true.mp returns k mem
  rw [lookup] at ok
  simp only [Bool.and_eq_true] at ok
  exact (h.not_halted returns ok.1 ok.2 rfl).elim

/-- Every helper of `configure` except the body and the joins that lead to its event. -/
private def silent : List Nat :=
  [2, 3, 10, 11, 12, 13, 14, 15, 18, 24, 27, 28, 29, 30, 32, 33, 61, 62, 63, 64, 65, 66, 67,
    68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 83, 85, 88, 100, 106, 112, 113, 117, 118, 119, 121,
    122, 128, 130, 131, 135, 138, 139, 140, 141, 142, 143, 147, 148, 149, 151, 153, 154, 155, 156,
    157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 168, 174, 177, 178, 180, 181, 183, 185, 186,
    192, 194, 195, 198, 199, 200, 201, 203, 204, 205, 206, 210, 211, 212]

private theorem silentClosed : LogSilentSet prog silent = true := by decide +kernel

theorem cfgSilent {s : Sevm} {b d : Devm} {M : Mem} {G k : Nat} {S : List B256} {f : SFunc}
    (mem : k ∈ silent) (lookup : prog[k]? = some f)
    (run : SFunc.Run prog s (St b S M G) f (.returned d)) : d.logs = b.logs := by
  have ok := List.all_eq_true.mp silentClosed k mem
  rw [lookup] at ok
  have h := Bool.and_eq_true_iff.mp ok
  exact SFunc.Run.logs_of_logSilent_any silentClosed h.1 h.2 run

end Blanc.Lift.FlatSafeOwner.Config
