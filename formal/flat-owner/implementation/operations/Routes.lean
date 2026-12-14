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
  | 89 => [manager]
  | 91 => [verify]
  | 120 => [allowed]
  | 122 => [valid]
  | _ => []

def stores (n : Nat) := List.replicate n write
def finish (n : Nat) := stores n ++ [manager]
def configure := [[manager, verify] ++ finish 7, [manager, verify] ++ finish 1]
def retire := [[manager, verify] ++ finish 3]
def edit := [[allowed, verify] ++ finish 7, [allowed, verify, valid] ++ finish 11,
              [allowed, verify, valid, verify] ++ finish 11]
def reset := [[verify, verify] ++ finish 14, [manager, verify, verify] ++ finish 14]

def summary : Nat → List (List Event)
  | 0 => configure ++ retire ++ edit ++ reset ++ [[], [verify]]
  | 2 | 13 | 14 => [finish 7]
  | 3 | 16 => [[manager]]
  | 9 | 10 | 11 => [[verify, verify] ++ finish 14]
  | 15 => [finish 11]
  | 24 | 25 | 44 | 45 | 46 | 47 | 48 | 49 | 50 | 78 | 80 | 104 | 129 | 177 | 178 => [[verify]]
  | 52 => []
  | 57 | 160 => retire
  | 61 | 162 => edit
  | 66 | 166 => reset
  | 84 | 180 => configure
  | 88 => [stores 6]
  | 93 => [verify :: finish 14]
  | 97 => [stores 2]
  | 100 | 149 => [stores 11]
  | 137 => [stores 14]
  | 143 => [stores 9]
  | _ => [[]]

private def internal := (List.range 159).filter
  (fun k => decide (k ∉ [0,1,55,64,72,76,85,86,87,124,136]))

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

private theorem checked : (List.range 183).all (fun k => match prog[k]? with
    | some f => safe f && (scan f).all (fun x => decide (x ∈ summary k))
    | none => false) = true := by decide +kernel

theorem entry {k : Nat} {f : SFunc} (lookup : prog[k]? = some f) :
    safe f = true ∧ ∀ x ∈ scan f, x ∈ summary k := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [show prog.length = 183 by decide +kernel] at bound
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
