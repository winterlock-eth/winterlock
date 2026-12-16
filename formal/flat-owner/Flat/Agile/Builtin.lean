import Flat.Agile.Model

/-! Built-in profiles and delegated code (D17, contract 05870c16).

Three profiles ship with the owner: leanSPHINCS-f (code 1), the original
leanSPHINCS (2) and WOTS D6 (3). Their descriptors come from constants, the
profile table never holds them, and one is present exactly when its pinned
verifier's code hash matches: the owner checks it in place and calls the
verifier directly, so the adapter is neither called nor needed. Any other
profile is read from the table and needs its adapter and dependency, and
neither may be an EIP-7702 delegation (code beginning with 0xef).

The Agile machine abstracts presence as an observation (`Env.observe`).
`env` instantiates it from the chain's code, the table and the built-ins,
so every Agile result applies with built-in profiles alongside configured
ones. Code and hashes are abstract; one result names its binding premise. -/
namespace Flat.Builtin

open Agile Policy

/-- `Profiles.Profile`. -/
structure Profile where
  adapter : Nat
  runtime : Nat
  dependency : Nat
  dependencyRuntime : Nat
  parameters : Nat
  oneTime : Bool
deriving DecidableEq

/-- The executing chain: the code at each address and its EXTCODEHASH. -/
structure Chain where
  code : Nat → List Nat
  codehash : Nat → Nat

/-- `Profiles._plain`: the account has code and the code is not an EIP-7702
delegation (`0xef0100 || target`). No contract's code begins with 0xef (EIP-3541). -/
def plain (c : Chain) (a : Nat) : Bool :=
  match c.code a with
  | [] => false
  | b :: _ => b != 0xef

/-- `Profiles.present`, for a profile that is not built in. -/
def present (c : Chain) (p : Profile) : Bool :=
  plain c p.adapter && c.codehash p.adapter == p.runtime &&
    (if p.dependency = 0 then p.dependencyRuntime == 0
     else plain c p.dependency && c.codehash p.dependency == p.dependencyRuntime)

/-- The pinned IDs and descriptors of the three built-in profiles. -/
structure Builtins where
  id : Fin 3 → Nat
  profile : Fin 3 → Profile

/-- `Profiles.builtin`: which built-in an ID names, if any. -/
def Builtins.code (b : Builtins) (x : Nat) : Option (Fin 3) :=
  if x = b.id 0 then some 0 else if x = b.id 1 then some 1 else if x = b.id 2 then some 2 else none

/-- `FlatOwner._profile`: built-ins come from code, others from the table. -/
def profileOf (b : Builtins) (table : Nat → Profile) (x : Nat) : Profile :=
  match b.code x with
  | some i => b.profile i
  | none => table x

/-- `FlatOwner._present`: a built-in needs only its pinned verifier. -/
def presentAt (b : Builtins) (c : Chain) (x : Nat) (p : Profile) : Bool :=
  match b.code x with
  | some _ => c.codehash p.dependency == p.dependencyRuntime
  | none => present c p

/-- `FlatOwner._keep`: the table never stores a built-in. -/
def keep (b : Builtins) (table : Nat → Profile) (x : Nat) (p : Profile) : Nat → Profile :=
  match b.code x with
  | some _ => table
  | none => fun y => if y = x then p else table y

variable {b : Builtins} {c c' : Chain} {p : Profile} {x : Nat} {table : Nat → Profile}

/-- Delegated adapter code is refused. -/
theorem delegated_adapter {rest : List Nat} (h : c.code p.adapter = 0xef :: rest) :
    present c p = false := by
  simp [present, plain, h]

/-- Delegated verifier code is refused. -/
theorem delegated_dependency {rest : List Nat} (dep : p.dependency ≠ 0)
    (h : c.code p.dependency = 0xef :: rest) : present c p = false := by
  simp [present, plain, h, dep]

/-- An address without code is refused. -/
theorem missing_adapter (h : c.code p.adapter = []) : present c p = false := by
  simp [present, plain, h]

/-- A present configured profile's adapter and verifier are ordinary code
with the pinned hashes. -/
theorem present_plain (ok : present c p = true) :
    plain c p.adapter = true ∧ c.codehash p.adapter = p.runtime ∧
    (p.dependency ≠ 0 → plain c p.dependency = true ∧
      c.codehash p.dependency = p.dependencyRuntime) := by
  simp only [present, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨plainA, hashA⟩, dep⟩ := ok
  refine ⟨plainA, hashA, fun ne => ?_⟩
  simp only [ne, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at dep
  exact dep

theorem builtin_profile {i : Fin 3} (hb : b.code x = some i) (table : Nat → Profile) :
    profileOf b table x = b.profile i := by
  simp [profileOf, hb]

/-- A built-in is present exactly when its pinned verifier's code hash
matches, whatever the table and whatever is (or is not) at its adapter. -/
theorem builtin_present {i : Fin 3} (hb : b.code x = some i) :
    presentAt b c x (profileOf b table x) =
      (c.codehash (b.profile i).dependency == (b.profile i).dependencyRuntime) := by
  simp [presentAt, profileOf, hb]

theorem builtin_ignores_adapter {i : Fin 3} {table' : Nat → Profile} (hb : b.code x = some i)
    (same : c.codehash (b.profile i).dependency = c'.codehash (b.profile i).dependency) :
    presentAt b c x (profileOf b table x) = presentAt b c' x (profileOf b table' x) := by
  rw [builtin_present hb, builtin_present hb, same]

/-- Configured profiles are unchanged. -/
theorem configured_present (hb : b.code x = none) :
    profileOf b table x = table x ∧ presentAt b c x (profileOf b table x) = present c (table x) := by
  simp [profileOf, presentAt, hb]

/-- Under the binding premise for the one pinned hash, a present built-in's
verifier is exactly the pinned code, which is not a delegation. -/
theorem builtin_not_delegated {i : Fin 3} {v : List Nat} (hb : b.code x = some i)
    (ok : presentAt b c x (profileOf b table x) = true)
    (binding : c.codehash (b.profile i).dependency = (b.profile i).dependencyRuntime →
      c.code (b.profile i).dependency = v)
    (deployed : ∃ first rest, v = first :: rest ∧ first ≠ 0xef) :
    c.code (b.profile i).dependency = v ∧ plain c (b.profile i).dependency = true := by
  rw [builtin_present hb, beq_iff_eq] at ok
  have code := binding ok
  obtain ⟨first, rest, rfl, ne⟩ := deployed
  exact ⟨code, by simp [plain, code, ne]⟩

theorem keep_builtin {i : Fin 3} (hb : b.code x = some i) (p : Profile) :
    keep b table x p = table := by
  simp [keep, hb]

/-- Enabling profiles never writes a built-in's table entry. -/
theorem table_never_builtin {i : Fin 3} (hb : b.code x = some i) (writes : List (Nat × Profile)) :
    (writes.foldl (fun t w => keep b t w.1 w.2) table) x = table x := by
  induction writes generalizing table with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    unfold keep
    cases hw : b.code w.1 with
    | some _ => rfl
    | none =>
      have ne : x ≠ w.1 := fun eq => by rw [eq] at hb; rw [hb] at hw; contradiction
      simp [ne]

/-! The Agile machine's observation, instantiated from the chain. -/

/-- The descriptor the Agile model observes: the whole profile. -/
def describe (p : Profile) : Descriptor :=
  ⟨p.oneTime, p.adapter, p.runtime, p.dependency, p.dependencyRuntime, p.parameters⟩

def undescribe (z : Descriptor) : Profile :=
  ⟨z.adapter, z.codeHash, z.dependencies, z.format, z.parameters, z.oneTime⟩

theorem undescribe_describe (p : Profile) : undescribe (describe p) = p := rfl

theorem describe_oneTime (p : Profile) : (describe p).oneTime = p.oneTime := rfl

/-- Presence by the contract's rule: the observed profile is the one the
owner would read for the scheme's ID, and only if it is present. -/
def env (b : Builtins) (c : Chain) (table : Nat → Profile) (idOf : Profile → Nat)
    (verify : Key → Statement → Sig → Bool) : Env where
  digest z := idOf (undescribe z)
  observe v :=
    let p := profileOf b table (ident v)
    if presentAt b c (ident v) p then some (describe p) else none
  verify := verify

theorem agile_present (idOf : Profile → Nat) (verify : Key → Statement → Sig → Bool) (v : Scheme) :
    Agile.present (env b c table idOf verify) v =
      (presentAt b c (ident v) (profileOf b table (ident v)) &&
        decide ((profileOf b table (ident v)).oneTime = kind v ∧
          idOf (profileOf b table (ident v)) = ident v)) := by
  unfold Agile.present env
  by_cases h : presentAt b c (ident v) (profileOf b table (ident v)) = true
  · simp only [h, ↓reduceIte, Option.any_some, describe_oneTime, undescribe_describe,
      Bool.true_and, Bool.decide_and]
    congr 1
  · simp [h]

/-- In the Agile machine a built-in scheme with its pinned ID is present
exactly when the verifier's code hash matches, so admission, retirement,
manager checks and every Agile result apply to it as to a configured profile. -/
theorem agile_builtin {i : Fin 3} {idOf : Profile → Nat} {verify : Key → Statement → Sig → Bool}
    {v : Scheme} (hb : b.code (ident v) = some i) (pinned : idOf (b.profile i) = ident v)
    (form : (b.profile i).oneTime = kind v) :
    Agile.present (env b c table idOf verify) v =
      (c.codehash (b.profile i).dependency == (b.profile i).dependencyRuntime) := by
  rw [agile_present, builtin_present hb, builtin_profile hb]
  simp [pinned, form]

end Flat.Builtin
