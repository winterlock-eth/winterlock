import Flat.Store.Reset
import Flat.Local.Networks

namespace Flat.Store.Examples
open Local.Networks

def constant : Hash := ⟨fun _ => 0, fun _ _ _ => 0⟩
def facts : Store.Rules := ⟨fun _ _ _ _ => true, fun _ _ _ _ => true, fun _ _ => Example.w⟩
def runCompact (ps : List Local.Packet) :=
  ps.foldlM (fun s p => applyPacket constant facts 99 s (pack constant p)) (start constant 0 7 1 100)

/-- A deliberately lossy commitment models keeping only epoch and count.
The comparison premise is essential for preserving rejections. -/
theorem comparison_matters :
    first 101 ≠ first 102 ∧ compress constant (first 101) = compress constant (first 102) ∧
    (run [add 102, follow]).isSome = false ∧
    (runCompact [add 102, follow]).isSome = true := by decide

end Flat.Store.Examples
