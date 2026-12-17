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
  | manager | verify | allowed | valid | write | current
  deriving DecidableEq, Repr
open Event

/-- Entry numbers of the marked helpers: `_manager` (0x164d), `_verify` (0x172d),
`_current` (0x16b2, the deadline check), `_allowed` (0x230c) and `_valid` (0x2644). -/
def mark : Nat → List Event
  | 119 => [manager]
  | 122 => [verify]
  | 168 => [current]
  | 169 => [allowed]
  | 171 => [valid]
  | _ => []

def stores (n : Nat) := List.replicate n write
def finish (n : Nat) := stores n ++ [manager]
def configure := [[manager, current, verify] ++ finish 7, [manager, current, verify] ++ finish 1]
def retire := [[manager, current, verify] ++ finish 2]
def edit := [[current, allowed, verify] ++ finish 9, [current, allowed, verify] ++ finish 8,
              [current, allowed, verify, valid] ++ finish 9, [current, allowed, verify, valid] ++ finish 8,
              [current, allowed, verify, valid, verify] ++ finish 9,
              [current, allowed, verify, valid, verify] ++ finish 8]
def reset := [[current, current, verify, verify] ++ finish 12, [current, current, verify, verify] ++ finish 11,
              [current, current, manager, verify, verify] ++ finish 12,
              [current, current, manager, verify, verify] ++ finish 11]

def summary : Nat → List (List Event)
  | 0 => configure ++ retire ++ edit ++ reset ++ [[], [verify]]
  | 4 => [finish 7, finish 1]
  | 5 | 21 | 23 => [[manager]]
  | 7 | 8 => [[verify, verify] ++ finish 12, [verify, verify] ++ finish 11]
  | 9 | 25 | 26 | 54 | 55 | 56 | 57 | 58 | 59 | 60 | 111 | 115 | 126 | 137 | 234 | 237 => [[verify]]
  | 19 | 20 | 22 => [finish 9, finish 8]
  | 75 | 202 => [stores 6, stores 5]
  | 78 => []
  | 87 | 216 => edit
  | 93 | 220 => retire
  | 107 | 232 => configure
  | 109 | 233 => reset
  | 118 => [stores 6, []]
  | 124 => [verify :: finish 12, verify :: finish 11]
  | 133 => [stores 2]
  | 136 | 207 => [stores 9, stores 8]
  | 187 => [stores 12, stores 11]
  | _ => [[]]

private def internal := (List.range 213).filter
  (fun k => decide (k ∉ [0,1,81,91,116]))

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

private theorem checked : (List.range 238).all (fun k => match prog[k]? with
    | some f => safe f && (scan f).all (fun x => decide (x ∈ summary k))
    | none => false) = true := by decide +kernel

theorem entry {k : Nat} {f : SFunc} (lookup : prog[k]? = some f) :
    safe f = true ∧ ∀ x ∈ scan f, x ∈ summary k := by
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [show prog.length = 238 by decide +kernel] at bound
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
