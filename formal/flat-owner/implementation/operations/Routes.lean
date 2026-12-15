import FlatV.RetireCalls

/-! A finite summary of all successful paths in the lifted runtime. Entries
are indices in the checked certificate. Each call is checked against its
summary independently, including back edges. -/
namespace Blanc.Lift.FlatSafeOwner.Routes
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

inductive Event where
  | manager | verify | allowed | valid | write
  deriving DecidableEq, Repr
open Event

def mark : Nat → List Event
  | 90 => [manager]
  | 92 => [verify]
  | 123 => [allowed]
  | 125 => [valid]
  | _ => []

def stores (n : Nat) := List.replicate n write
def finish (n : Nat) := stores n ++ [manager]
def configure := [[manager, verify] ++ finish 7, [manager, verify] ++ finish 1]
def retire := [[manager, verify] ++ finish 3]
def edit := [[allowed, verify] ++ finish 8, [allowed, verify, valid] ++ finish 12,
              [allowed, verify, valid, verify] ++ finish 12]
def reset := [[verify, verify] ++ finish 15, [manager, verify, verify] ++ finish 15]

def summary : Nat → List (List Event)
  | 0 => configure ++ retire ++ edit ++ reset ++ [[], [verify]]
  | 3 => [finish 7]
  | 14 | 15 => [finish 8]
  | 4 | 17 => [[manager]]
  | 10 | 11 | 12 => [[verify, verify] ++ finish 15]
  | 16 => [finish 12]
  | 25 | 26 | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 79 | 81 | 105 | 130 | 178 | 179 => [[verify]]
  | 53 => []
  | 59 | 161 => retire
  | 65 | 164 => edit
  | 71 | 168 => reset
  | 85 | 181 => configure
  | 89 => [stores 6]
  | 94 => [verify :: finish 15]
  | 98 => [stores 2]
  | 101 | 149 => [stores 12]
  | 137 => [stores 15]
  | 143 => [stores 10]
  | _ => [[]]

private def internal := (List.range 159).filter
  (fun k => decide (k ∉ [0,1,2,55,57,69,77,86,87,88,115]))

private theorem returns : NoHaltSet prog internal = true := by decide +kernel

def isStore : Ninst → Bool
  | .reg .sstore => true
  | _ => false

def safe : SFunc → Bool
  | .branch f g => safe f && safe g
  | .branchTo f _ | .dest f | .pcAt _ f => safe f
  | .callNext k f => decide (k ∈ internal) && safe f
  | .last l => l != .selfdestruct
  | .next n f => (isStore n || keeps n) && safe f
  | _ => true

def scan : SFunc → List (List Event)
  | .branch f g => scan f ++ scan g
  | .branchTo f k => scan f ++ summary k
  | .last .revert | .undefined => []
  | .last _ | .ret => [[]]
  | .next n f => if isStore n then (scan f).map (write :: ·) else scan f
  | .dest f | .pcAt _ f => scan f
  | .jump k => summary k
  | .callNext k f =>
    (summary k).flatMap (fun x => (scan f).map fun y => mark k ++ (x ++ y))

private theorem checked : (List.range 184).all (fun k => match prog[k]? with
    | some f => safe f && (scan f).all (fun x => decide (x ∈ summary k))
    | none => false) = true := by decide +kernel

theorem entry {k : Nat} {f : SFunc} (lookup : prog[k]? = some f) :
    safe f = true ∧ ∀ x ∈ scan f, x ∈ summary k := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [show prog.length = 184 by decide +kernel] at bound
  have h := List.all_eq_true.mp checked k (List.mem_range.mpr bound)
  rw [lookup] at h
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h

theorem noEarlyExit {s : Sevm} {b d : Devm} {k : Nat} {f g : SFunc}
    (ok : safe (.callNext k f) = true) (lookup : prog[k]? = some g)
    (h : SFunc.Run prog s b g (.halted d)) : False := by
  simp only [safe, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hf := List.all_eq_true.mp returns k ok.1
  rw [lookup] at hf
  simp only [Bool.and_eq_true] at hf
  exact h.not_halted returns hf.1 hf.2 rfl
end Blanc.Lift.FlatSafeOwner.Routes
