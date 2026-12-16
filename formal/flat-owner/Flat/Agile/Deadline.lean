import Flat.Agile.Machine

/-! Signed deadlines (D17, contract 05870c16). Every management statement
names the last block time at which it may land: configuration, an edit with
its possession proof (one deadline for both), group retirement (an edit
variant here) and the two halves of a reset, each with its own deadline.
The deadline is part of the signed message, so the signature oracle sees it.
Safe approvals carry none: the Safe nonce bounds them.

The clock `now` is the executing block's timestamp, an input to each step.
Nothing here assumes block times are increasing, or even ordered, except
`Clocked`, which says so explicitly. Real time can differ from block time
(an Arbitrum block may carry a time up to 24 hours early); that gap is
outside the model. -/
namespace Flat.Deadline

open Agile Policy

/-- A management signature and the last block time at which it may land
(`FlatOwner.Signed`). -/
structure Signed where
  deadline : Nat
  proof : Sig
deriving DecidableEq

/-- The contract's management calls. Group retirement is the edit variant
with a `retire` operation and carries the grant's deadline. The possession
proof of a new reusable key signs the grant's deadline. -/
inductive Action where
  | configure (r : Order) (signed : Signed)
  | edit (era : Reconcile.Plan) (req : Local.Request) (grant : Signed) (possession : Sig)
  | reset (c : Reconcile.Consent) (release accept : Signed)

def Action.deadlines : Action → List Nat
  | .configure _ s => [s.deadline]
  | .edit _ _ g _ => [g.deadline]
  | .reset _ r a => [r.deadline, a.deadline]

/-- `FlatOwner._current` for every deadline of the call: `Expired` when the
block time is after it. -/
def current (now : Nat) (a : Action) : Bool := a.deadlines.all fun x => decide (now ≤ x)

/-- The call without its deadlines, as the deadline-free machine sees it. -/
def plain : Action → Agile.Action
  | .configure r s => .configure r s.proof
  | .edit era req g x => .edit era ⟨req, g.proof, x⟩
  | .reset c r a => .reset c r.proof a.proof

/-- The statements that sign a deadline. -/
def managed : Statement → Bool
  | .configure .. | .edit .. | .possession .. | .reset .. => true
  | _ => false

/-- The deadline each statement of a call signs. A reset's release and
acceptance sign their own. -/
def deadlineOf : Action → Statement → Nat
  | .configure _ s, _ => s.deadline
  | .edit _ _ g _, _ => g.deadline
  | .reset _ r _, .reset .release _ => r.deadline
  | .reset _ _ a, _ => a.deadline

structure Env where
  digest : Descriptor → Nat
  observe : Scheme → Option Descriptor
  /-- A management statement verifies together with the deadline it signs. -/
  signed : Key → Statement → Nat → Sig → Bool
  /-- Safe approvals: no deadline. -/
  approve : Key → Statement → Sig → Bool

/-- The deadline-free oracle for one call: every management statement is
checked with the deadline that call carries for it. -/
def Env.signing (e : Env) (a : Action) : Agile.Env where
  digest := e.digest
  observe := e.observe
  verify k m sig := if managed m then e.signed k m (deadlineOf a m) sig else e.approve k m sig

/-- The oracle for approvals, which never consults a management statement. -/
def Env.votes (e : Env) : Agile.Env where
  digest := e.digest
  observe := e.observe
  verify k m sig := if managed m then false else e.approve k m sig

def step (e : Env) (d : Domain) (now : Nat) (s : Agile.State) (a : Action)
    (survivor : Agile.Row) : Option Agile.State :=
  if current now a then Agile.step (e.signing a) d s (plain a) survivor else none

/-- A reverted call leaves the state as it was. -/
def settle (e : Env) (d : Domain) (now : Nat) (s : Agile.State) (a : Action)
    (survivor : Agile.Row) : Agile.State :=
  (step e d now s a survivor).getD s

/-- Each step has its own block time and verification facts. No order on
the times. -/
inductive Run (d : Domain) : Agile.State → Agile.State → Prop where
  | refl (s : Agile.State) : Run d s s
  | next {s t u e now a survivor} : Run d s t → step e d now t a survivor = some u → Run d s u

/-- Explicit clock hypothesis: one chain's block times never decrease (they
need not increase). Ethereum, Base and Arbitrum all guarantee this. The
second index is the time of the latest step. -/
inductive Clocked (d : Domain) : Agile.State → Nat → Agile.State → Nat → Prop where
  | refl (s : Agile.State) (time : Nat) : Clocked d s time s time
  | next {s t u : Agile.State} {start before now : Nat} {e a survivor} :
      Clocked d s start t before → before ≤ now → step e d now t a survivor = some u →
      Clocked d s start u now

def commit (h : Agile.Hash) (e : Env) (d : Domain) (now : Nat) (s : Agile.Machine) (a : Action)
    (r : Agile.Row) :=
  (step e d now s.state a r).map fun t => Agile.Machine.mk t (updateRoots h s.state s.db (plain a))

inductive Reach (h : Agile.Hash) (d : Domain) (p : Reconcile.Plan) : Agile.Machine → Prop where
  | beginAt : Reach h d p (start h p)
  | next {s t e now a r} : Reach h d p s → commit h e d now s a r = some t → Reach h d p t

/-- The signer of statement `m` under key `k` released it only with deadline `D`. -/
def Only (e : Env) (k : Key) (m : Statement) (D : Nat) : Prop :=
  ∀ D' sig, e.signed k m D' sig = true → D' = D

variable {e : Env} {d : Domain} {now x : Nat} {s t u : Agile.State} {a : Action} {r : Agile.Row}
  {era : Reconcile.Plan} {req : Local.Request} {g : Signed} {y : Sig}
  {order : Order} {c : Reconcile.Consent} {rel acc : Signed}

theorem current_iff : current now a = true ↔ ∀ x ∈ a.deadlines, now ≤ x := by
  simp [current, List.all_eq_true]

/-- An expired statement changes nothing: the call reverts. -/
theorem expired (mem : x ∈ a.deadlines) (late : x < now) : step e d now s a r = none := by
  have stale : current now a = false := by
    cases h : current now a with
    | false => rfl
    | true => exact absurd (current_iff.mp h x mem) (Nat.not_le_of_lt late)
  simp [step, stale]

theorem unchanged (mem : x ∈ a.deadlines) (late : x < now) : settle e d now s a r = s := by
  simp [settle, expired mem late]

/-- A call that lands was current and is the deadline-free step under the
oracle that binds its deadlines. -/
theorem lands (ok : step e d now s a r = some t) :
    (∀ x ∈ a.deadlines, now ≤ x) ∧ Agile.step (e.signing a) d s (plain a) r = some t := by
  unfold step at ok
  split at ok
  · exact ⟨current_iff.mp (by assumption), ok⟩
  · contradiction

theorem forget (run : Run d s t) : Agile.Run d s t := by
  induction run with
  | refl => exact .refl _
  | next _ ok ih => exact .next ih (lands ok).2

theorem clocked_run {start finish : Nat} (run : Clocked d s start t finish) : Run d s t := by
  induction run with
  | refl => exact .refl _
  | next _ _ ok ih => exact .next ih ok

theorem clock_mono {start finish : Nat} (run : Clocked d s start t finish) : start ≤ finish := by
  induction run with
  | refl => exact Nat.le_refl _
  | next _ le _ ih => exact Nat.le_trans ih le

/-- Under the clock hypothesis a statement stays expired: once a block later
than its deadline is on the chain, no later call can carry it. -/
theorem stays_expired {start finish : Nat} (run : Clocked d s start t finish)
    (mem : x ∈ a.deadlines) (late : x < start) (after : finish ≤ now) :
    step e d now t a r = none :=
  expired mem (Nat.lt_of_lt_of_le late (Nat.le_trans (clock_mono run) after))

theorem forget_reach {h : Agile.Hash} {p : Reconcile.Plan} {m : Agile.Machine} (run : Reach h d p m) :
    Agile.Reach h d p m := by
  induction run with
  | beginAt => exact .beginAt
  | @next s _ e _ a r _ ok ih =>
    obtain ⟨t, hs, rfl⟩ := Option.map_eq_some_iff.mp ok
    have next : Agile.commit h (e.signing a) d s (plain a) r =
        some ⟨t, updateRoots h s.state s.db (plain a)⟩ := by
      simp [Agile.commit, (lands hs).2]
    exact .next ih next

/-! The safety results of the deadline-free machine, for calls with deadlines. -/

theorem retained {f : Agile.Env} (run : Run d (Agile.initial era) t)
    (start : present f (scheme era.key) = true) :
    ∃ i k stamp, row t i = some (k,stamp) ∧ k.rights.manage = true ∧
      kind (scheme k.key) = false ∧ t.catalog (scheme k.key) = .enabled :=
  Agile.retained (forget run) start

theorem permanent {v : Scheme} (run : Run d s t) (dead : s.catalog v = .retired) :
    t.catalog v = .retired :=
  Agile.permanent (forget run) dead

theorem registered (run : Run d (Agile.initial era) t) : Local.Valid t.ledger.current.base.book :=
  Agile.registered (forget run)

theorem known (run : Run d (Agile.initial era) t) : Policy.Known t.ledger :=
  Agile.known (forget run)

/-- The configuration signature covers its deadline, and the block time is at most that. -/
theorem configured (ok : step e d now s (.configure order g) r = some t) :
    now ≤ g.deadline ∧ t.ledger = s.ledger ∧ t.catalog = toggle s.catalog order ∧
    manager (e.signing (.configure order g)) s order.signer = true ∧
    canSwitch order.action (s.catalog order.target) = true ∧
    order.era = s.ledger.current.base.era ∧
    ∃ k, row s order.signer = some (k,order.stamp) ∧
      e.signed k.key (.configure d order) g.deadline g.proof = true := by
  obtain ⟨time, hs⟩ := lands ok
  obtain ⟨l, cat, mgr, phase, hera, k, hr, sig⟩ := Agile.configured hs
  exact ⟨time _ (by simp [Action.deadlines]), l, cat, mgr, phase, hera, k, hr,
    by simpa [Env.signing, managed, deadlineOf] using sig⟩

/-- The grant signature covers its deadline. -/
theorem issuer_active (ok : step e d now s (.edit era req g y) r = some t) :
    now ≤ g.deadline ∧
    ∃ k, Local.issuer s.ledger.current.base.book req = some (k,req.registration) ∧
      active e.votes s.catalog (scheme k.key) = true ∧
      e.signed k.key (.edit d era req) g.deadline g.proof = true := by
  obtain ⟨time, hs⟩ := lands ok
  obtain ⟨k, hi, act, sig⟩ := Agile.issuer_active hs
  exact ⟨time _ (by simp [Action.deadlines]), k, hi, act,
    by simpa [Env.signing, managed, deadlineOf] using sig⟩

/-- The possession proof of a new reusable key signs the grant's deadline. -/
theorem possession_required {old : Local.Group} {i id pk : Nat} {rights : Rights}
    (ok : step e d now s (.edit era req g y) r = some t)
    (op : req.op = .set old i (some ⟨.reusable id pk, rights⟩)) :
    active e.votes s.catalog (.reusable id) = true ∧
    e.signed (.reusable id pk) (.possession d era req) g.deadline y = true := by
  obtain ⟨act, sig⟩ := Agile.possession_required (lands ok).2 op
  exact ⟨act, by simpa [Env.signing, managed, deadlineOf] using sig⟩

theorem active_signing {c : Catalog} {v : Scheme} :
    active (e.signing a) c v = active e.votes c v := rfl

theorem limited {k j : Credential} {prior : Local.Group} {i : Nat}
    (ok : step e d now s (.edit era req g y) r = some t)
    (actor : Local.issuer s.ledger.current.base.book req = some (k,req.registration))
    (device : k.rights.manage = false) (op : req.op = .set prior i (some j)) :
    req.source = req.target ∧ Within j.rights k.rights ∧
    active e.votes s.catalog (scheme j.key) = true := by
  have hs : Agile.step (e.signing (.edit era req g y)) d s (.edit era ⟨req, g.proof, y⟩) r =
      some t := (lands ok).2
  obtain ⟨same, within, act⟩ := Agile.limited hs actor device op
  exact ⟨same, within, by rw [← active_signing (a := .edit era req g y)]; exact act⟩

/-- The release and the acceptance each sign their own deadline, and the
block time is at most both. -/
theorem reset_keys (ok : step e d now s (.reset c rel acc) r = some t) :
    now ≤ rel.deadline ∧ now ≤ acc.deadline ∧
    c.owner = d.owner ∧ c.chain = d.chain ∧
    t.ledger.current.base = Reconcile.clean c.next ∧
    active e.votes s.catalog (scheme c.next.key) = true ∧
    e.signed c.next.key (.reset .accept c) acc.deadline acc.proof = true ∧
    ∃ k stamp, (s.ledger.current.base.book c.group).get c.id = some (k,stamp) ∧
      k.rights.canRelease = true ∧ active e.votes s.catalog (scheme k.key) = true ∧
      e.signed k.key (.reset .release c) rel.deadline rel.proof = true := by
  obtain ⟨time, hs⟩ := lands ok
  obtain ⟨ho, hn, ht, act, accept, k, stamp, hr, can, act', release⟩ := Agile.reset_keys hs
  exact ⟨time _ (by simp [Action.deadlines]), time _ (by simp [Action.deadlines]),
    ho, hn, ht, act, by simpa [Env.signing, managed, deadlineOf] using accept,
    k, stamp, hr, can, act', by simpa [Env.signing, managed, deadlineOf] using release⟩

/-- A configuration its signer signed only with deadline `D` lands at block
time at most `D`, whatever deadline the submitter claims. -/
theorem configure_until {D : Nat} (ok : step e d now s (.configure order g) r = some t)
    (only : ∀ k, row s order.signer = some (k,order.stamp) →
      Only e k.key (.configure d order) D) : now ≤ D := by
  obtain ⟨time, _, _, _, _, _, k, hr, sig⟩ := configured ok
  exact only k hr _ _ sig ▸ time

theorem edit_until {D : Nat} (ok : step e d now s (.edit era req g y) r = some t)
    (only : ∀ k, Local.issuer s.ledger.current.base.book req = some (k,req.registration) →
      Only e k.key (.edit d era req) D) : now ≤ D := by
  obtain ⟨time, k, hi, _, sig⟩ := issuer_active ok
  exact only k hi _ _ sig ▸ time

theorem release_until {D : Nat} (ok : step e d now s (.reset c rel acc) r = some t)
    (only : ∀ k stamp, (s.ledger.current.base.book c.group).get c.id = some (k,stamp) →
      Only e k.key (.reset .release c) D) : now ≤ D := by
  obtain ⟨time, _, _, _, _, _, _, k, stamp, hr, _, _, sig⟩ := reset_keys ok
  exact only k stamp hr _ _ sig ▸ time

theorem accept_until {D : Nat} (ok : step e d now s (.reset c rel acc) r = some t)
    (only : Only e c.next.key (.reset .accept c) D) : now ≤ D := by
  obtain ⟨_, time, _, _, _, _, sig, _⟩ := reset_keys ok
  exact only _ _ sig ▸ time

theorem group_retired {n : Nat} {f : Agile.Env} {m : Demand} {ap : Approval}
    (ok : step e d now s (.edit era req g y) r = some t)
    (op : req.op = .retire n) (later : Run d t u)
    (old : ap.era = era) (group : ap.group = req.target) (stamp : ap.stamp.epoch ≤ n) :
    base f d u m ap = false :=
  Agile.group_retired (p := ⟨req, g.proof, y⟩) (lands ok).2 op (forget later) old group stamp

theorem reset_retired {f : Agile.Env} {m : Demand} {ap : Approval}
    (ok : step e d now s (.reset c rel acc) r = some t) (later : Run d t u)
    (old : ap.era.height ≤ s.ledger.current.base.era.height) : base f d u m ap = false :=
  Agile.reset_retired (lands ok).2 (forget later) old

theorem same_approvals (a : Action) (c : Catalog) (era : Reconcile.Plan) :
    ((rules (e.signing a) d c).ordinary era).approvals = ((rules e.votes d c).ordinary era).approvals := by
  funext g stamp
  simp only [rules, checks]
  congr 1

/-- Approvals are unaffected by the deadlines of any call. -/
theorem approvals (a : Action) (m : Demand) (ap : Approval) :
    base (e.signing a) d s m ap = base e.votes d s m ap := by
  simp only [base, Reconcile.accepts, Local.accepts, same_approvals]

theorem vote_sound {h : Agile.Hash} {pol : Policies} {m : Agile.Machine}
    {dm : Demand} {ap : Approval} {xs : Path} (yes : vote h pol e.votes d m dm ap xs = true) :
    dm.account.chain = d.chain ∧ ap.q.account = dm.account ∧
    nonceOf ap.q.purpose = dm.nonce ∧ ap.q.hash = dm.hash ∧
    ap.era = m.state.ledger.current.base.era ∧
    ∃ f k, pol dm.account = some f ∧
      row m.state ⟨ap.group,ap.q.id⟩ = some (k,ap.stamp) ∧
      permits k.rights ap.q = true ∧ active e.votes m.state.catalog (scheme k.key) = true ∧
      f.allow (purpose ap.q.purpose,scheme k.key) = true :=
  Agile.vote_sound yes

theorem strict_vote {h : Agile.Hash} {pol : Policies} {p : Reconcile.Plan} {m : Agile.Machine}
    {dm : Demand} {ap : Approval} {xs : Path} {f : Filter} {cap : Nat}
    (run : Reach h d p m) (yes : vote h pol e.votes d m dm ap xs = true)
    (hf : pol dm.account = some f) (strict : f.mode = .history cap)
    (bindingHash : ∀ real, m.state.ledger.paths ap.group ap.q.id = some real →
      root h real = root h xs → real = xs) :
    m.state.ledger.paths ap.group ap.q.id = some xs ∧ xs.length ≤ cap ∧
    (∀ fact ∈ xs, f.allow fact = true) ∧
    Policy.accepts (fun _ => f.allow) (rules e.votes d m.state.catalog) d.owner dm.account
      m.state.ledger ap.era ap.group ap.stamp ap.q = true :=
  Agile.strict_vote (forget_reach run) yes hf strict bindingHash

end Flat.Deadline
