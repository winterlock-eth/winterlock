import Flat.Boundary.Consumer
import Flat.Safe.Model

/-! Ordinary Safe execution after decoding the same counted contract
signatures in both layers. An unknown approval format has no report.
A deployment must establish this decoding relation independently. -/
namespace Flat.Boundary.Guard
open Agile Policy

structure Config where
  account : Account
  owners : List Nat
  threshold : Nat
  digest : Safe.Tx → Nat
  -- Trusted owner resolution at the current block, not supplied by a wallet.
  resolve : Nat → Option (Env × Machine)
  -- Untrusted decoded fields attached to this very signature.
  era : Safe.Vote → Reconcile.Plan
  path : Safe.Vote → Path

def demand (c : Config) (tx : Safe.Tx) : Demand :=
  ⟨tx.account,some tx.nonce,c.digest tx⟩

def approval (c : Config) (v : Safe.Vote) : Approval :=
  ⟨c.era v,v.group,v.stamp,v.query⟩

def report (c : Config) (tx : Safe.Tx) (v : Safe.Vote) : Option Facts :=
  match c.resolve v.owner with
  | none => none
  | some (e,s) => inspect e ⟨v.owner,c.account.chain⟩ s (demand c tx) (approval c v)

def plain (c : Config) : Safe.Rules :=
  ⟨c.account,c.owners,c.threshold,c.digest,fun tx v => (report c tx v).isSome⟩

def integrated (c : Config) (h : Hash) (pol : Policies) : Safe.Rules :=
  ⟨c.account,c.owners,c.threshold,c.digest,fun tx v =>
    (c.resolve v.owner).any fun (e,s) =>
      Agile.vote h pol e ⟨v.owner,c.account.chain⟩ s (demand c tx) (approval c v) (c.path v)⟩

def guardedVote (c : Config) (h : Hash) (pol : Policies) (tx : Safe.Tx) (v : Safe.Vote) :=
  (report c tx v).any (evaluate h pol .sequential (c.path v))

def guard (c : Config) (h : Hash) (pol : Policies) (tx : Safe.Tx) (vs : List Safe.Vote) :=
  (vs.take c.threshold).all (guardedVote c h pol tx)

def guarded (c : Config) (h : Hash) (pol : Policies) (a : Safe.Attempt) : Safe.Attempt :=
  {a with otherChecks := guard c h pol a.tx a.votes && a.otherChecks}

variable (c : Config) (h : Hash) (pol : Policies) (tx : Safe.Tx)

theorem one (v : Safe.Vote) :
    (integrated c h pol).verify tx v =
      ((plain c).verify tx v && guardedVote c h pol tx v) := by
  cases hr : c.resolve v.owner with
  | none => simp [integrated,plain,report,hr]
  | some pair =>
    rcases pair with ⟨e,s⟩
    simp only [integrated,plain,hr,Option.any_some,guardedVote,report]
    rw [← equivalent]
    unfold consume
    cases inspect e ⟨v.owner,c.account.chain⟩ s (demand c tx) (approval c v) <;> rfl

theorem same_threshold (vs : List Safe.Vote) :
    Safe.check (integrated c h pol) tx vs =
      (Safe.check (plain c) tx vs && guard c h pol tx vs) := by
  have paired : ∀ l : List Safe.Vote,
      l.all (fun v => c.owners.contains v.owner && (integrated c h pol).verify tx v) =
      (l.all (fun v => c.owners.contains v.owner && (plain c).verify tx v) &&
        l.all (guardedVote c h pol tx)) := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
      simp only [List.all_cons]
      rw [ih,one]
      simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]
  unfold Safe.check guard
  dsimp only
  rw [Bool.and_assoc]
  exact congrArg (fun b => decide (tx.account = c.account ∧ 0 < c.threshold ∧
    (vs.take c.threshold).length = c.threshold ∧
    ((vs.take c.threshold).map Safe.Vote.owner).Pairwise (· < ·)) && b) (paired (vs.take c.threshold))

theorem same_execution (n : Nat) (a : Safe.Attempt) :
    Safe.commits (plain c) n (guarded c h pol a) =
      Safe.commits (integrated c h pol) n a := by
  simp only [Safe.commits,guarded,same_threshold,Bool.and_assoc] <;> rfl

theorem counted {n : Nat} {a : Safe.Attempt} {v : Safe.Vote}
    (ok : Safe.commits (plain c) n (guarded c h pol a) = true)
    (used : v ∈ a.votes.take c.threshold) :
    ∃ f, report c a.tx v = some f ∧ evaluate h pol .sequential (c.path v) f = true := by
  have hg := (Safe.committed ok).2.2.2.1
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hg).1 v used
  cases hr : report c a.tx v <;> simp [guardedVote,hr] at hv
  exact ⟨_,rfl,hv⟩

end Flat.Boundary.Guard
