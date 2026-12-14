import Owner.Props
import Flat.Safe.Model

/-! Test the containment boundary of the current hierarchical owner.
Grant arbitrary verification success to one exact WOTS leaf. Independence
of other keys is an assumption of this experiment, not a hash-function proof. -/
namespace Flat.Safe.Leaf

structure Id where
  root : Nat
  chain : Nat
  owner : Nat
  safe : Nat
  slot : Owner.Slot
  setting : Nat
  start : Nat
  index : Nat
deriving DecidableEq

def Id.nonce (k : Id) := k.start + k.index / 2

def expose (w : Owner.World) (k : Id) : Owner.World :=
  { w with wots := fun root chain owner safe slot setting start index tx sig =>
      decide (Id.mk root chain owner safe slot setting start index = k) ||
        w.wots root chain owner safe slot setting start index tx sig }

variable {w : Owner.World} {k : Id} {e : Owner.Env} {s u : Owner.State}
  {safe : Nat} {slot : Owner.Slot} {which : Fin 2} {tx : Owner.SafeTx} {sig : Owner.Sig}

theorem same_step (w : Owner.World) (k : Id) (e : Owner.Env) (s : Owner.State) (c : Owner.Call) :
    Owner.step (expose w k) e s c = Owner.step w e s c := by cases c <;> rfl

theorem same_calls (w : Owner.World) (k : Id) (e : Owner.Env) (s : Owner.State)
    (cs : List Owner.Call) : Owner.run (expose w k) e s cs = Owner.run w e s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [Owner.run, same_step]
    cases Owner.step w e s c <;> simp [ih]

theorem same_messages (w : Owner.World) (k : Id) (e : Owner.Env) (s : Owner.State)
    (a h : Nat) (i : Owner.Slot) (proof : Owner.Sig) :
    Owner.counts (expose w k) e s (.message a i h proof) = Owner.counts w e s (.message a i h proof) ∧
    Owner.counts (expose w k) e s (.approved a h) = Owner.counts w e s (.approved a h) :=
  ⟨rfl,rfl⟩

/-- All the constraints on a transaction whose owner verdict changes. -/
structure Scope (k : Id) (e : Owner.Env) (s : Owner.State) (a : Nat) (i : Owner.Slot)
    (choice : Fin 2) (t : Owner.SafeTx) : Prop where
  chain : e.chain = k.chain
  owner : e.owner = k.owner
  account : a = k.safe
  slot : i = k.slot
  active : Owner.Holds s k.slot k.setting
  enrolled : ∃ tree, s.trees k.safe k.slot = some tree ∧ tree.root = k.root ∧
    tree.setting = k.setting ∧ tree.start = k.start
  nonce : t.nonce = k.nonce
  which : choice.val = k.index % 2

theorem confined (changed : Owner.txCounts (expose w k) e s safe slot which tx sig ≠
    Owner.txCounts w e s safe slot which tx sig) : Scope k e s safe slot which tx := by
  cases hs : s.slots slot with
  | none => simp [Owner.txCounts,hs] at changed
  | some h =>
    cases ht : s.trees safe slot with
    | none => simp [Owner.txCounts,ht,hs] at changed
    | some tree =>
      have valid : tree.setting = h.setting ∧ tree.start ≤ tx.nonce ∧
          tx.nonce - tree.start < 2 ^ (tree.height - 1) := by
        apply Classical.byContradiction; intro no
        simp [Owner.txCounts,hs,ht,no] at changed
      have eq : Id.mk tree.root e.chain e.owner safe slot tree.setting tree.start
          ((tx.nonce - tree.start) * 2 + which.val) = k := by
        apply Classical.byContradiction; intro no
        simp [Owner.txCounts,hs,ht,expose,no] at changed
      subst k
      refine ⟨rfl,rfl,rfl,rfl,⟨h,hs,valid.1.symm⟩,⟨tree,ht,rfl,rfl,rfl⟩,?_,?_⟩
      · simp only [Id.nonce]; omega
      · dsimp; omega

theorem cleared (gone : ¬Owner.Holds s k.slot k.setting) (used : k.setting ≤ s.counter)
    (later : Owner.Steps w e s u) :
    Owner.txCounts (expose w k) e u safe slot which tx sig =
    Owner.txCounts w e u safe slot which tx sig := by
  apply Classical.byContradiction; intro changed
  exact Owner.cleared_stays_cleared later used gone (confined changed).active

/-- An actual replacement enrolment also ends the old leaf, including on
subsequent histories that retain the device in the same slot. -/
theorem replaced {mid : Owner.State} {t : Owner.Tree} {root height start : Nat}
    {proof : Owner.Sig} (inv : Owner.Inv s) (old : s.trees k.safe k.slot = some t)
    (setting : t.setting = k.setting) (beginAt : t.start = k.start)
    (replace : Owner.step w e s (.enrol k.safe k.slot root height start proof) = some mid)
    (later : Owner.Steps w e mid u) :
    Owner.txCounts (expose w k) e u safe slot which tx sig =
    Owner.txCounts w e u safe slot which tx sig := by
  apply Classical.byContradiction; intro changed
  obtain ⟨now,hn,_,hsetting,hstart⟩ := (confined changed).enrolled
  obtain ⟨next,hnext,grow⟩ := Owner.enrol_grows inv replace
  obtain ⟨last,hlast,order⟩ := Owner.trees_later (Owner.inv_step inv replace) later next hnext
  rw [hn] at hlast
  cases Option.some.inj hlast
  have before := grow t old
  have past : t.Before now := order.elim (fun h => h.symm ▸ before) (fun h => before.trans h)
  exact past.seed_ne ⟨setting.trans hsetting.symm,beginAt.trans hstart.symm⟩

end Flat.Safe.Leaf
