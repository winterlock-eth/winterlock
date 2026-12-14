import Device.OneTime

/-! One actual tree, any number of clients. Events are ordered at first
disclosure. Network reads are snapshots, possibly taken much earlier.
The durable record of a use also covers a crash before disclosure. -/
namespace Flat.Safe.Coverage

open Device.OneTime
abbrev Event := Device.OneTime.Sig Nat
abbrev Log := Tree Nat

structure View where
  nonce : Nat
  rpc : List Event
  relayer : List Event
  service : List Event

def Seen (v : View) (e : Event) := e ∈ v.rpc ∨ e ∈ v.relayer ∨ e ∈ v.service

def Holds (l : Log) (e : Event) := used l.uses e.index = some e.digest

/-- Only observations verified against this tree enter the view. A passing
check implies a matching record, still present when the signature leaves. -/
def Pass (l : Log) (v : View) := ∀ e, Seen v e → Holds l e

/-- The signer has already written and read back any new record. -/
structure Allowed (l : Log) (v : View) (e : Event) : Prop where
  current : v.nonce ≤ e.nonce
  checked : Pass l v
  decision : Device.OneTime.decide l e.nonce e.digest = .sign e.index

/-- Prior releases at other indices need no visibility for this decision.
For a release at this index, either the authoritative log remembers it
or a checked source returned it in time. -/
def Covered (out : List Event) (l : Log) (v : View) (e : Event) :=
  ∀ old ∈ out, old.index = e.index → Holds l old ∨ Seen v old

variable {l : Log} {v : View} {e old : Event} {out : List Event}

theorem agrees (h : Allowed l v e) (same : old.index = e.index)
    (visible : Holds l old ∨ Seen v old) : old.digest = e.digest := by
  have previous := visible.elim id (h.checked old)
  unfold Holds at previous
  rw [same,(decide_sign h.decision).1] at previous
  exact (Option.some.inj previous).symm

/-- A conflicting disclosure is evidence of BOTH missing local history
and missing visibility at the last effective check. -/
theorem missed (h : Allowed l v e) (same : old.index = e.index) (diff : old.digest ≠ e.digest) :
    ¬Holds l old ∧ old ∉ v.rpc ∧ old ∉ v.relayer ∧ old ∉ v.service := by
  have hidden : ¬(Holds l old ∨ Seen v old) := fun x => diff (agrees h same x)
  simp only [Seen,not_or] at hidden
  exact hidden

theorem single_store (complete : ∀ a ∈ out, Holds l a) (v : View) (e : Event) :
    Covered out l v e := fun a ha _ => .inl (complete a ha)

theorem complete_queue (complete : ∀ a ∈ out, a ∈ v.relayer) (l : Log) (e : Event) :
    Covered out l v e := fun a ha _ => .inr (.inr (.inl (complete a ha)))

theorem complete_union (visible : ∀ a ∈ out, a ∈ v.rpc ∨ a ∈ v.relayer ∨ a ∈ v.service)
    (l : Log) (e : Event) : Covered out l v e := fun a ha _ => .inr (visible a ha)

/-- For an accurate Safe nonce, a previous release at a spent nonce is
irrelevant. The same tree's start must be preserved across clients. -/
theorem spent (h : Allowed l v e) (past : old.nonce < v.nonce)
    (slot : old.index / 2 = old.nonce - l.start) (inside : l.start ≤ old.nonce) :
    old.index ≠ e.index := by
  obtain ⟨_,_,idx⟩ := decide_sign h.decision
  have current := h.current
  omega

/-- If all earlier releases are from this tree and every one whose nonce
can still be signed is covered, spent nonces need no scan for uniqueness. -/
theorem pending (h : Allowed l v e)
    (valid : ∀ a ∈ out, a.index / 2 = a.nonce - l.start ∧ l.start ≤ a.nonce)
    (allLive : ∀ a ∈ out, v.nonce ≤ a.nonce → Holds l a ∨ Seen v a) : Covered out l v e := by
  intro a ha same
  obtain ⟨index, inside⟩ := valid a ha
  exact allLive a ha (Nat.le_of_not_gt fun lt => spent h lt index inside same)

inductive Trace : List Event → Prop where
  | start : Trace []
  | publish {out : List Event} {l : Log} {v : View} {e : Event} : Trace out → Allowed l v e → Covered out l v e → Trace (e :: out)

theorem no_reuse (trace : Trace out) : OnePer out := by
  induction trace with
  | start => simp [OnePer]
  | @publish out l v e _ allowed known ih =>
    intro x mx y my same
    rcases List.mem_cons.mp mx with rfl | hx <;> rcases List.mem_cons.mp my with rfl | hy
    · rfl
    · exact (agrees allowed same.symm (known y hy same.symm)).symm
    · exact agrees allowed same (known x hx same)
    · exact ih x hx y hy same

/-- A restore never allocates from a doubtful log. The optional identical
retry uses a recorded signature, including its original index, verbatim.
The caller must authenticate that these are genuine saved outputs. -/
structure Saved where
  event : Event
  bytes : List Nat

def retry (saved : List Saved) (n digest : Nat) :=
  saved.find? fun x => x.event.nonce == n && x.event.digest == digest

theorem retry_only {saved : List Saved} {n digest : Nat} {s : Saved}
    (ok : retry saved n digest = some s) :
    s ∈ saved ∧ s.event.nonce = n ∧ s.event.digest = digest := by
  refine ⟨List.mem_of_find?_eq_some ok,?_⟩
  simpa using List.find?_some ok

theorem retry_preserves {saved : List Saved} {n digest : Nat} {s : Saved}
    (authentic : ∀ a ∈ saved, a.event ∈ out) (history : OnePer out)
    (ok : retry saved n digest = some s) : OnePer (s.event :: out) := by
  have prior := authentic s (retry_only ok).1
  have incl : ∀ x ∈ s.event :: out, x ∈ out := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact prior
    · exact hx
  exact fun x hx y hy => history x (incl x hx) y (incl y hy)

/-- A lifetime per actual secret instance. The history includes the outputs
of retired signers too. A replacement gets a distinct instance. -/
structure Lifetime where
  initial : Log
  last : Dev Nat
  continuous : Reach (Dev.new initial) last

/-- Physical leaf identity must determine the instance and index. In
particular, assigning different labels to copies of a seed cannot help.
Each lifetime may contain many crashes, restarts and repeated requests. -/
theorem rotation {I K : Type} (runs : I → Lifetime) (key : I → Nat → K)
    (disjoint : ∀ i j x y, key i x = key j y → i = j ∧ x = y)
    (i j : I) (a b : Event) (ha : a ∈ (runs i).last.out) (hb : b ∈ (runs j).last.out)
    (same : key i a.index = key j b.index) : a.digest = b.digest := by
  obtain ⟨rfl,idx⟩ := disjoint i j _ _ same
  exact (safe _ (runs i).continuous).1 a ha b hb idx

end Flat.Safe.Coverage
