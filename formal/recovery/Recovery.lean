import SysModel.Tx
import Stateless

/-!
# Recovery of one Safe nonce

Fix a chain, Safe, current nonce and the *entire* agreed cancellation digest.
A write is a successful durable append. Refusals, retries and requests dropped
before recording leave the log unchanged. No rollback, copy or override.
-/

namespace SysModel.Reserve

open Device.OneTime

abbrev Log := Tree Nat

/-- At the nonce of interest, a second distinct digest must be the agreed
cancel. Writes at all other nonces are unrestricted. -/
inductive History (n cancel : Nat) : Log → Prop
  | fresh (start count : Nat) : History n cancel ⟨start, count, []⟩
  | record {t : Log} {m hash : Nat} {u : Use Nat} :
      History n cancel t →
      Device.OneTime.decide t m hash = .write u →
      (m = n → used t.uses ((n - t.start) * 2) ≠ none → hash = cancel) →
      History n cancel {t with uses := t.uses ++ [(u.index, u.digest)]}

private theorem other (l : List (Nat × Nat)) (i j h : Nat) (ne : j ≠ i) :
    used (l ++ [(j,h)]) i = used l i := by
  induction l with
  | nil => simp [used, ne]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp [used, ih]

private theorem second {t : Log} {m n h : Nat} {u : Use Nat}
    (inside : t.start ≤ n) (w : Device.OneTime.decide t m h = .write u)
    (idx : u.index = (n - t.start) * 2 + 1) :
    m = n ∧ used t.uses ((n - t.start) * 2) ≠ none := by
  simp only [Device.OneTime.decide] at w
  split at w; · cases w
  split at w; · cases w
  split at w; · cases w
  split at w; · cases w
  split at w
  · cases w; simp only at idx; omega
  next taken =>
    split at w
    · cases w
      simp only at idx
      have eq : m = n := by omega
      exact ⟨eq, eq ▸ taken⟩
    · cases w

/-- Arbitrarily many requests cannot consume the reserve for a different hash. -/
theorem preserved {n c : Nat} {t : Log} (hist : History n c t) (lo : t.start ≤ n) :
    used t.uses ((n - t.start) * 2 + 1) = none ∨
    used t.uses ((n - t.start) * 2 + 1) = some c := by
  induction hist with
  | fresh => exact .inl rfl
  | @record t m h u _ w rule ih =>
    change t.start ≤ n at lo
    simp only
    by_cases idx : u.index = (n - t.start) * 2 + 1
    · obtain ⟨eq, taken⟩ := second lo w idx
      obtain ⟨free, digest, _⟩ := decide_write w
      right
      rw [← idx, used_append_none _ _ _ free, digest, rule eq taken]
    · rw [other _ _ _ _ idx]
      exact ih lo

/-- The actual device loop, either a retry or one successful write then sign. -/
def CanSign (t : Log) (n h : Nat) : Prop :=
  (∃ i, Device.OneTime.decide t n h = .sign i) ∨
  (∃ u t', Device.OneTime.decide t n h = .write u ∧ read t u = .ok t' ∧
    Device.OneTime.decide t' n h = .sign u.index)

theorem can_cancel {n c : Nat} {t : Log} (hist : History n c t)
    (lo : t.start ≤ n) (hi : n - t.start < t.nonces) : CanSign t n c := by
  cases e : Device.OneTime.decide t n c with
  | sign i => exact .inl ⟨i, e⟩
  | write u => exact .inr ⟨u, _, e, write_reads e, write_then_sign e⟩
  | refuse r =>
    rcases preserved hist lo with b | b <;>
      simp [Device.OneTime.decide, b, Nat.not_lt.mpr lo, Nat.not_le.mpr hi] at e <;>
      (split at e <;> first | contradiction | (split at e <;> contradiction))

/-- The zero-based transaction picker used by the existing system search. -/
theorem pick_cancel {n c count : Nat} {uses : List Tx.Use}
    (hist : History n c ⟨0, count, uses⟩) (inside : n < count) :
    Tx.pick count uses n c ≠ none := by
  rcases can_cancel hist (Nat.zero_le _) inside with ⟨i, e⟩ | ⟨u, _, e, _, _⟩ <;>
    simp [Tx.pick, e]

/-! ## From the signing rule to eventual nonce progress

An owner has one vote, regardless of how many devices can sign for it.
An external signature can be an already held approval or a cooperative
non-Winterlock owner. Time has no fixed bound on response or inclusion.
-/

structure Safe where
  owners : List Nat
  threshold : Nat
  positive : 0 < threshold

def Quorum (s : Safe) (eligible : Nat → Prop) : Prop :=
  ∃ voters : List Nat, voters.Nodup ∧ s.threshold ≤ voters.length ∧
    ∀ o ∈ voters, o ∈ s.owners ∧ eligible o

structure Sources where
  external : Nat → Nat → Prop
  /-- Available, cooperating devices with a valid enrollment for this Safe. -/
  device : Nat → Log → Prop

def Able (a : Sources) (n h o : Nat) : Prop :=
  a.external o h ∨ ∃ t, a.device o t ∧ CanSign t n h

def Prepared (a : Sources) (n c o : Nat) : Prop :=
  a.external o c ∨ ∃ t, a.device o t ∧ History n c t ∧ t.start ≤ n ∧ n - t.start < t.nonces

theorem ready {a : Sources} {n c o : Nat} (p : Prepared a n c o) : Able a n c o := by
  rcases p with ext | ⟨t, dev, hist, lo, hi⟩
  · exact .inl ext
  · exact .inr ⟨t, dev, can_cancel hist lo hi⟩

structure Run where
  nonce : Nat → Nat
  /-- Valid signatures available to the executor at time i, for hash h, by o. -/
  vote : Nat → Nat → Nat → Prop

  /-- A committed Safe transaction (not just broadcast or reverted). -/
  executed : Nat → Nat → Prop

def Progress (r : Run) (n : Nat) : Prop := ∃ i, n < r.nonce i

/-- One step is either a wait or a single committed threshold transaction.
Only the prefix up to the first advancement uses this snapshot of owners,
available approvals and signing devices. -/
structure Valid (s : Safe) (a : Sources) (r : Run) (n : Nat) : Prop where
  initial : r.nonce 0 = n
  sound : ∀ i h o, r.nonce i = n → r.vote i h o → Able a n h o
  threshold : ∀ i h, r.nonce i = n → r.executed i h → Quorum s (r.vote i h)
  commit : ∀ i h, r.executed i h → r.nonce (i+1) = r.nonce i + 1
  waitStep : ∀ i, (¬ ∃ h, r.executed i h) → r.nonce (i+1) = r.nonce i

/-- While the nonce stays open, each capable owner eventually delivers,
approvals persist, and an executable quorum gets included. Another
transaction winning the race also counts as nonce progress. -/
structure Fair (s : Safe) (a : Sources) (r : Run) (n c : Nat) : Prop where
  collect : ∀ o ∈ s.owners, Able a n c o → ∃ i, r.nonce i ≠ n ∨ r.vote i c o
  keep : ∀ i j o, i ≤ j → r.nonce j = n → r.vote i c o → r.vote j c o
  includeTx : ∀ i, r.nonce i = n → Quorum s (r.vote i c) → ∃ j h, i ≤ j ∧ r.executed j h

variable {s : Safe} {a : Sources} {r : Run} {n c : Nat}

theorem stationary (v : Valid s a r n) (stuck : ¬ Progress r n) (i : Nat) :
    r.nonce i = n := by
  induction i with
  | zero => exact v.initial
  | succ i ih =>
    by_cases exec : ∃ h, r.executed i h
    · obtain ⟨h, e⟩ := exec
      exact False.elim (stuck ⟨i+1, by rw [v.commit i h e, ih]; omega⟩)
    · exact (v.waitStep i exec).trans ih

/-- Necessary even with perfect delivery. One common hash must have
enough distinct possible votes somewhere in the initial snapshot. -/
theorem necessary (v : Valid s a r n) (progress : Progress r n) :
    ∃ h, Quorum s (Able a n h) := by
  apply Classical.byContradiction
  intro impossible
  have fixed : ∀ i, r.nonce i = n := by
    intro i
    induction i with
    | zero => exact v.initial
    | succ i ih =>
      refine (v.waitStep i ?_).trans ih
      rintro ⟨h, exec⟩
      obtain ⟨xs, nd, len, votes⟩ := v.threshold i h ih exec
      exact impossible ⟨h, xs, nd, len, fun o ho =>
        ⟨(votes o ho).1, v.sound i h o ih (votes o ho).2⟩⟩
  obtain ⟨i, lt⟩ := progress
  exact Nat.lt_irrefl n ((fixed i) ▸ lt)

private theorem together {p : Nat → Nat → Prop} (v : List Nat)
    (eventual : ∀ o ∈ v, ∃ i, p i o)
    (keep : ∀ i j o, i ≤ j → p i o → p j o) :
    ∃ i, ∀ o ∈ v, p i o := by
  induction v with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨i, first⟩ := eventual x (by simp)
    obtain ⟨j, rest⟩ := ih (fun o ho => eventual o (by simp [ho]))
    refine ⟨max i j, ?_⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | tail
    · exact keep i _ _ (Nat.le_max_left ..) first
    · exact keep j _ _ (Nat.le_max_right ..) (rest o tail)

/-- Every fair run advances past n, for arbitrary threshold and any mixture
of owners satisfying the common cancellation hypothesis. -/
theorem live (v : Valid s a r n) (q : Quorum s (Prepared a n c))
    (f : Fair s a r n c) : Progress r n := by
  by_cases done : Progress r n
  · exact done
  have fixed := stationary v done
  obtain ⟨xs, distinct, enough, members⟩ := q
  have eventual : ∀ o ∈ xs, ∃ i, r.vote i c o := by
    intro o ho
    obtain ⟨i, outcome⟩ := f.collect o (members o ho).1 (ready (members o ho).2)
    exact ⟨i, outcome.resolve_left (fun ne => ne (fixed i))⟩
  obtain ⟨i, votes⟩ := together (p := fun i o => r.vote i c o) xs eventual
    (fun i j o le => f.keep i j o le (fixed j))
  obtain ⟨j, h, _, executed⟩ := f.includeTx i (fixed i)
    ⟨xs, distinct, enough, fun o ho => ⟨(members o ho).1, votes o ho⟩⟩
  exact ⟨j+1, by rw [v.commit j h executed, fixed j]; omega⟩

/-- The progress hypotheses are satisfiable for every prepared quorum.
In this witness everyone delivers immediately and the agreed cancel commits. -/
theorem witness (q : Quorum s (Prepared a n c)) :
    ∃ r, Valid s a r n ∧ Fair s a r n c ∧ r.executed 0 c ∧ Progress r n := by
  let run : Run := {
    nonce := fun i => if i = 0 then n else n + 1
    vote := fun i h o => i = 0 ∧ h = c ∧ o ∈ s.owners ∧ Able a n h o
    executed := fun i h => i = 0 ∧ h = c }
  have quorum : Quorum s (run.vote 0 c) := by
    obtain ⟨xs, nd, len, members⟩ := q
    exact ⟨xs, nd, len, fun o ho =>
      ⟨(members o ho).1, rfl, rfl, (members o ho).1, ready (members o ho).2⟩⟩
  have valid : Valid s a run n := by
    refine ⟨rfl, fun _ _ _ _ e => e.2.2.2, ?_, ?_, ?_⟩
    · rintro i h _ ⟨rfl, rfl⟩
      exact quorum
    · rintro i h ⟨rfl, _⟩
      rfl
    · intro i wait
      have ne : i ≠ 0 := fun eq => wait ⟨c, eq, rfl⟩
      simp [run, ne]
  have fair : Fair s a run n c := by
    refine ⟨fun o mem able => ⟨0, .inr ⟨rfl, rfl, mem, able⟩⟩, ?_, ?_⟩
    · intro i j o le fixed vote
      have eq : j = 0 := by simpa [run] using fixed
      exact ⟨eq, vote.2⟩
    · intro i fixed _
      have eq : i = 0 := by simpa [run] using fixed
      exact ⟨i, c, Nat.le_refl _, eq, rfl⟩
  exact ⟨run, valid, fair, ⟨rfl, rfl⟩, live valid q fair⟩

/-- Rebase the clock after a successful transaction. The next nonce can
have a different threshold, owner set, enrollment, and cancellation hash. -/
def suffix (r : Run) (i : Nat) : Run where
  nonce j := r.nonce (i + j)
  vote j := r.vote (i + j)
  executed j := r.executed (i + j)

/-- Any finite target is eventually reached if each nonce along the way
has its own prepared quorum and fair execution. In particular, enrollment
and cooperation must hold again after a tree boundary or owner change. -/
theorem live_until (target : Nat) (r : Run)
    (renew : ∀ i, r.nonce i < target → ∃ s a c,
      Valid s a (suffix r i) (r.nonce i) ∧ Quorum s (Prepared a (r.nonce i) c) ∧
        Fair s a (suffix r i) (r.nonce i) c) :
    ∃ i, target ≤ r.nonce i := by
  suffices each : ∀ k, k ≤ target → ∃ i, k ≤ r.nonce i from each target (Nat.le_refl _)
  intro k
  induction k with
  | zero => exact fun _ => ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    intro le
    obtain ⟨i, reached⟩ := ih (by omega)
    by_cases enough : k + 1 ≤ r.nonce i
    · exact ⟨i, enough⟩
    obtain ⟨_, _, _, valid, q, fair⟩ := renew i (by omega)
    obtain ⟨j, advanced⟩ := live valid q fair
    change r.nonce i < r.nonce (i + j) at advanced
    exact ⟨i + j, by omega⟩

/-! ## Counterexamples -/

def both : Safe := ⟨[0, 1], 2, by decide⟩

private theorem two_needed {p : Nat → Prop} (q : Quorum both p) : p 0 ∧ p 1 := by
  obtain ⟨v, distinct, enough, members⟩ := q
  change 2 ≤ v.length at enough
  match v with
  | [] | [_] => simp at enough
  | x :: y :: xs =>
    obtain ⟨hx, px⟩ := members x (by simp)
    obtain ⟨hy, py⟩ := members y (by simp)
    simp [both] at hx hy
    have ne : x ≠ y := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Even unlimited signing by owner 0 cannot stand in for absent owner 1. -/
theorem unavailable : ¬ Quorum both (fun o => o = 0) := by
  intro q
  exact Nat.one_ne_zero (two_needed q).2

/-- Each signer made one payment and one cancellation, but the two
cancellations differ (e.g. refund fields). Both used the default policy. -/
def spent (payment cancel : Nat) : Log := ⟨0, 1, [(0, payment), (1, cancel)]⟩

private theorem local_history (p c : Nat) (ne : p ≠ c) : History 0 c (spent p c) := by
  have first : History 0 c ⟨0, 1, [(0,p)]⟩ :=
    .record (m := 0) (hash := p) (u := ⟨0,p⟩) (.fresh 0 1) (by simp [Device.OneTime.decide, used])
      (by simp [used])
  exact .record (m := 0) (hash := c) (u := ⟨1,c⟩) first
    (by simp [Device.OneTime.decide, used, ne]) (by simp)

private theorem only_two {p c h : Nat} (can : CanSign (spent p c) 0 h) : p = h ∨ c = h := by
  by_cases hp : p = h
  · exact .inl hp
  by_cases hc : c = h
  · exact .inr hc
  simp [CanSign, Device.OneTime.decide, spent, used, hp, hc] at can

def splitSources : Sources where
  external := fun _ _ => False
  device := fun o t => t = if o = 0 then spent 1 3 else spent 2 4

theorem split_cancel :
    Prepared splitSources 0 3 0 ∧ Prepared splitSources 0 4 1 ∧
    ¬ ∃ h, Quorum both (Able splitSources 0 h) := by
  refine ⟨.inr ⟨spent 1 3, rfl, local_history _ _ (by decide), by decide, by decide⟩,
    .inr ⟨spent 2 4, rfl, local_history _ _ (by decide), by decide, by decide⟩, ?_⟩
  rintro ⟨h, q⟩
  obtain ⟨x, y⟩ := two_needed q
  simp [Able, splitSources] at x y
  have := only_two x
  have := only_two y
  omega

theorem split_stuck (v : Valid both splitSources r 0) : ¬ Progress r 0 :=
  fun p => split_cancel.2.2 (necessary v p)

/-- The disagreement really admits an infinite fair run. Deliver
every available signature immediately. No transaction ever qualifies. -/
theorem fair_stall :
    ∃ r, Valid both splitSources r 0 ∧ (∀ h, Fair both splitSources r 0 h) ∧
      ¬ Progress r 0 := by
  let r : Run := ⟨fun _ => 0, fun _ => Able splitSources 0, fun _ _ => False⟩
  have v : Valid both splitSources r 0 :=
    ⟨rfl, fun _ _ _ _ e => e, fun _ _ _ e => False.elim e,
      fun _ _ e => False.elim e, fun _ _ => rfl⟩
  refine ⟨r, v, ?_, split_stuck v⟩
  intro h
  exact ⟨fun _ _ able => ⟨0, .inr able⟩, fun _ _ _ _ _ e => e,
    fun _ _ q => False.elim (split_cancel.2.2 ⟨h, q⟩)⟩

/-- A run with both signatures permanently available and no inclusion.
Even threshold-ready Safes can wait forever. -/
theorem no_inclusion :
    ∃ a r, Valid both a r 0 ∧ Quorum both (Prepared a 0 3) ∧
      (∀ i, Quorum both (r.vote i 3)) ∧ ¬ Progress r 0 := by
  let a : Sources := ⟨fun _ h => h = 3, fun _ _ => False⟩
  let r : Run := ⟨fun _ => 0, fun _ h _ => h = 3, fun _ _ => False⟩
  have bothVote (p : Nat → Prop) (all : ∀ o, p o) : Quorum both p :=
    ⟨[0,1], by decide, by decide, fun o ho => ⟨ho, all o⟩⟩
  refine ⟨a, r, ?_, bothVote _ (fun _ => .inl rfl), fun _ => bothVote _ (fun _ => rfl), ?_⟩
  · exact ⟨rfl, fun _ _ _ _ e => .inl e, fun _ _ _ e => False.elim e,
      fun _ _ e => False.elim e, fun _ _ => rfl⟩
  · simp [Progress, r]

/-! ## Hypothetical direct cancellation with a device key

The deployed owner has no such transaction signature type. Assume a future
verifier accepts a dedicated cancellation domain under the active slot key.
For this one Safe, chain and slot, represent that domain by a separate
constructor. Other spending on this key shares the same budget.
-/

namespace Hypothetical

inductive Digest where
  | cancel (hash : Nat)
  | other (hash : Nat)
  deriving DecidableEq

abbrev Budget := Device.Stateless.Budget Digest

def CanApprove (b : Budget) (h : Nat) : Prop :=
  Device.Stateless.decide b (.cancel h) = .sign ∨
    ∃ d b', Device.Stateless.decide b (.cancel h) = .write d ∧
      Device.Stateless.read b d = .ok b' ∧ Device.Stateless.decide b' (.cancel h) = .sign

/-- Characterize the device loop including its last-digest retry at the limit. -/
theorem capacity (b : Budget) (h : Nat) :
    CanApprove b h ↔ b.last = some (.cancel h) ∨ b.count < b.limit := by
  constructor
  · rintro (reuse | ⟨d, b', w, _, _⟩)
    · exact .inl (Device.Stateless.decide_sign reuse)
    · right
      simp only [Device.Stateless.decide] at w
      split at w; · cases w
      split at w; · cases w
      omega
  · intro ok
    cases e : Device.Stateless.decide b (.cancel h) with
    | sign => exact .inl e
    | write d =>
      have rd := (Device.Stateless.write_reads e).2
      exact .inr ⟨d, _, e, rd, Device.Stateless.write_then_sign e rd⟩
    | spent =>
      rcases ok with last | free
      · simp [Device.Stateless.decide, last] at e
      · simp [Device.Stateless.decide, Nat.not_le.mpr free] at e
        split at e <;> contradiction

/-- Only owner 1 has the hypothetical route, only for owner 0's cancel.
No extra owner is introduced. -/
def rescue (b : Budget) : Sources :=
  { splitSources with external := fun o h => o = 1 ∧ h = 3 ∧ CanApprove b h }

/-- For the split-cancellation example a single extra signature suffices,
including when neither owner has any unused WOTS key at the nonce. -/
theorem rescued {b : Budget} (spare : b.count < b.limit ∨ b.last = some (.cancel 3))
    (v : Valid both (rescue b) r 0) (f : Fair both (rescue b) r 0 3) : Progress r 0 := by
  apply live v _ f
  refine ⟨[0,1], by decide, by decide, ?_⟩
  intro o ho
  simp at ho
  rcases ho with rfl | rfl
  · exact ⟨by decide, .inr ⟨spent 1 3, rfl, local_history _ _ (by decide), by decide, by decide⟩⟩
  · exact ⟨by decide, .inl ⟨rfl, rfl, (capacity b 3).mpr spare.symm⟩⟩

/-- A spent budget with no matching retry leaves the same deadlock. -/
theorem exhausted {b : Budget} (spentOut : b.count = b.limit)
    (other : b.last ≠ some (.cancel 3)) (v : Valid both (rescue b) r 0) : ¬ Progress r 0 := by
  intro p
  obtain ⟨h, xs, nd, len, all⟩ := necessary v p
  apply split_cancel.2.2
  refine ⟨h, xs, nd, len, ?_⟩
  intro o ho
  obtain ⟨mem, able⟩ := all o ho
  refine ⟨mem, ?_⟩
  rcases able with ext | device
  · obtain ⟨_, rfl, can⟩ := ext
    rcases (capacity b 3).mp can with last | free
    · contradiction
    · omega
  · exact .inr device

end Hypothetical
end SysModel.Reserve
