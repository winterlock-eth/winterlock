import Flat.Safe.Reserve

/-! One permanently pinned registry per underlying WOTS tree. The signer
authenticates a finalized state. Pending writes, including Safe batches,
can be reorganized. A finalized checkpoint never rolls back. -/
namespace Flat.Safe.Chain

structure Domain where
  account : Account
  start : Nat
  leaves : Nat
  hash : Tx → Nat
  -- Extract the digest in a next-reservation call from the signed body.
  next : Tx → Option Nat

abbrev Ledger := Nat → Option Nat
def extendsLog (l r : Ledger) := ∀ i x, l i = some x → r i = some x

def put (d : Domain) (l : Ledger) (i x : Nat) : Option Ledger :=
  if i < d.leaves ∧ x ≠ 0 ∧ (l i = none ∨ l i = some x) then
    some (fun j => if j = i then some x else l j)
  else none

structure Point where
  nonce : Nat
  log : Ledger

/-- External authorization and enrolment checks are abstracted by allowing
even arbitrary attempts to bind a leaf. Unauthorized writes could deny service. -/
def bind (d : Domain) (p : Point) (i x : Nat) : Point :=
  match put d p.log i x with
  | none => p
  | some l => ⟨p.nonce,l⟩

def proposedLog (d : Domain) (p : Point) (tx : Tx) : Option Ledger :=
  match d.next tx with
  | none => some p.log
  | some x => if p.nonce + 1 < d.start then none else put d p.log (2 * (p.nonce + 1 - d.start)) x

/-- MultiSendCallOnly sees the already incremented nonce. A conflict reverts
the inner batch. A failed inner call can still consume the outer nonce. -/
def batch (d : Domain) (p : Point) (w : Rules) (a : Attempt) : Point :=
  let n := p.nonce + 1
  let proposed := proposedLog d p a.tx
  let success := a.innerSuccess && proposed.isSome
  let accepted := commits w p.nonce { a with innerSuccess := success }
  if w.account = d.account ∧ accepted = true then
    ⟨n, if success then proposed.getD p.log else p.log⟩
  else p

def permits (d : Domain) (l : Ledger) (r : Reserve.Release) : Prop :=
  r.tx.account = d.account ∧ d.start ≤ r.tx.nonce ∧ r.index < d.leaves ∧
  r.index / 2 = r.tx.nonce - d.start ∧ l r.index = some (d.hash r.tx)

instance (d : Domain) (l : Ledger) (r : Reserve.Release) : Decidable (permits d l r) := by
  unfold permits
  infer_instance

/-- A client may restore any local snapshot. Only the authenticated
finalized ledger can unlock signing. Output includes undisclosed signatures. -/
inductive Trace (d : Domain) : Point → Point → List Reserve.Release → Prop where
  | start (n : Nat) : Trace d ⟨n,fun _ => none⟩ ⟨n,fun _ => none⟩ []
  | request {f p out} (i x : Nat) : Trace d f p out → Trace d f (bind d p i x) out
  | execute {f p out} (w : Rules) (a : Attempt) : Trace d f p out →
      Trace d f (batch d p w a) out
  | discard {f p out} : Trace d f p out → Trace d f f out
  | finalize {f p out} : Trace d f p out → Trace d p p out
  | sign {f p out} (r : Reserve.Release) : Trace d f p out → permits d f.log r →
      Trace d f p (r :: out)

variable {d : Domain} {l m : Ledger} {f p : Point} {i x : Nat}
  {out : List Reserve.Release} {r s : Reserve.Release}

theorem unchanged (l : Ledger) : extendsLog l l := fun _ _ h => h

theorem put_keeps (ok : put d l i x = some m) : extendsLog l m := by
  unfold put at ok
  split at ok
  · rename_i h
    cases Option.some.inj ok
    intro j y old
    by_cases hj : j = i
    · subst j
      simp [old] at h
      simp [h]
    · simp [hj,old]
  · contradiction

theorem bind_keeps (d : Domain) (p : Point) (i x : Nat) :
    extendsLog p.log (bind d p i x).log := by
  unfold bind
  split
  · exact unchanged _
  · exact put_keeps (by assumption)

theorem batch_keeps (d : Domain) (p : Point) (w : Rules) (a : Attempt) :
    extendsLog p.log (batch d p w a).log := by
  have kept : extendsLog p.log ((proposedLog d p a.tx).getD p.log) := by
    unfold proposedLog
    split
    · exact unchanged _
    · rename_i x _
      split
      · exact unchanged _
      · cases he : put d p.log (2 * (p.nonce + 1 - d.start)) x with
        | none => exact unchanged _
        | some _ => exact put_keeps he
  unfold batch
  dsimp only
  split
  · dsimp only
    split
    · exact kept
    · exact unchanged _
  · exact unchanged _

theorem old_proof (ext : extendsLog l m) (h : permits d l r) : permits d m r :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ext _ _ h.2.2.2.2⟩

theorem invariant (t : Trace d f p out) :
    extendsLog f.log p.log ∧ ∀ a ∈ out, permits d f.log a := by
  induction t with
  | start => exact ⟨unchanged _,by simp⟩
  | request i x _ ih => exact ⟨fun j y h => bind_keeps _ _ i x j y (ih.1 j y h),ih.2⟩
  | execute w a _ ih => exact ⟨fun j y h => batch_keeps _ _ w a j y (ih.1 j y h),ih.2⟩
  | discard _ ih => exact ⟨unchanged _,ih.2⟩
  | finalize _ ih => exact ⟨unchanged _,fun a h => old_proof ih.1 (ih.2 a h)⟩
  | sign a _ allowed ih =>
    refine ⟨ih.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | rest
    · exact allowed
    · exact ih.2 b rest

theorem no_reuse (t : Trace d f p out) (ha : r ∈ out) (hb : s ∈ out)
    (same : r.index = s.index) : d.hash r.tx = d.hash s.tx := by
  have a := ((invariant t).2 r ha).2.2.2.2
  have b := ((invariant t).2 s hb).2.2.2.2
  rw [same,b] at a
  exact (Option.some.inj a).symm

/-- A write in the transaction being signed, or any provisional ancestor,
cannot suffice for a new digest absent from the finalized checkpoint. -/
theorem too_late (missing : f.log r.index ≠ some (d.hash r.tx))
    (t : Trace d f p out) : r ∉ out :=
  fun h => missing ((invariant t).2 r h).2.2.2.2

/-- If the digest binds the signed batch body, a first payment already
reserved on a given leaf fixes its embedded choice of the next payment. -/
theorem plan_fixed (h : permits d l r) (k : permits d l s) (same : r.index = s.index)
    (binding : d.hash r.tx = d.hash s.tx → r.tx = s.tx) :
    d.next r.tx = d.next s.tx := by
  have x := h.2.2.2.2
  rw [same,k.2.2.2.2] at x
  exact congrArg d.next (binding (Option.some.inj x).symm)

end Flat.Safe.Chain
