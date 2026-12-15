import Flat.Agile.Lifetime
import Flat.Reconcile.Registration
import Flat.Safe.Model

/-! Give one exact WOTS leaf arbitrary verification success. Independence
of all other registrations and keys is a premise of this experiment. -/
namespace Flat.Safe.Leaf
open Agile

structure Id where
  domain : Domain
  registration : Reconcile.Registration
  account : Account
  verifier : Nat
  root : Nat
  start : Nat
  height : Nat
  index : Nat
deriving DecidableEq

def Id.nonce (k : Id) := k.start + k.index / 2

def expose (e : Env) (k : Id) : Env :=
  { e with verify := fun key stmt sig =>
    match stmt, key with
    | .leaf d era g stamp i gen a idx _, .wots v root start height =>
      decide (Id.mk d ⟨era,g,i,stamp⟩ a v root start height idx = k ∧
        gen = stamp.writes.length) || e.verify key stmt sig
    | _, _ => e.verify key stmt sig }

variable {e f : Env} {k : Id} {d : Domain} {s t u : Agile.State}
  {m : Demand} {a : Approval} {r : Row}

theorem same_step (e : Env) (k : Id) (d : Domain) (s : Agile.State) (act : Action) (r : Row) :
    Agile.step (expose e k) d s act r = Agile.step e d s act r := by
  cases act <;> rfl

theorem same_calls (e : Env) (k : Id) (d : Domain) (s : Agile.State)
    (cs : List (Action × Row)) :
    cs.foldlM (fun x c => Agile.step (expose e k) d x c.1 c.2) s =
    cs.foldlM (fun x c => Agile.step e d x c.1 c.2) s := by
  simp only [same_step]

/-- The grant can only change a rejection into acceptance. -/
theorem gained (changed : base (expose e k) d s m a ≠ base e d s m a) :
    base (expose e k) d s m a = true ∧ base e d s m a = false := by
  suffices keep : base e d s m a = true → base (expose e k) d s m a = true by
    cases before : base e d s m a <;> cases after : base (expose e k) d s m a <;> simp_all
  intro yes
  cases live : (s.ledger.current.base.book a.group).get a.q.id with
  | none => simp [base,Reconcile.accepts,Local.accepts,live] at yes
  | some pair =>
    rcases pair with ⟨⟨key,rights⟩,stamp⟩
    simp only [base,Reconcile.accepts,Local.accepts,live,Bool.and_eq_true] at yes ⊢
    refine ⟨yes.1,yes.2.1,yes.2.2.1,?_⟩
    have sig := yes.2.2.2
    cases key with
    | reusable _ _ => exact sig
    | wots _ _ _ _ =>
      cases purpose : a.q.purpose <;>
        simp only [Flat.check,purpose,rules,checks,checkKey,expose,Bool.and_eq_true,Bool.or_eq_true] at sig ⊢
      · exact ⟨sig.1,sig.2.1,.inr sig.2.2⟩
      · contradiction

/-- Every changed verdict needs the exact live registration and enabled
profile, with the Safe's digest, nonce, chain and leaf choice. -/
structure Scope (k : Id) (e : Env) (d : Domain) (s : Agile.State) (m : Demand) (a : Approval) : Prop where
  domain : d = k.domain
  chain : m.account.chain = d.chain
  account : m.account = k.account
  request : a.q.account = m.account
  registration : Reconcile.Registration.mk a.era a.group a.q.id a.stamp = k.registration
  era : k.registration.prior = s.ledger.current.base.era
  generation : a.q.gen = k.registration.stamp.writes.length
  enabled : active e s.catalog (.oneTime k.verifier) = true
  enrolled : ∃ rights, (s.ledger.current.base.book k.registration.group).get k.registration.row =
    some (⟨.wots k.verifier k.root k.start k.height,rights⟩,k.registration.stamp) ∧
    permits rights a.q = true
  hash : a.q.hash = m.hash
  nonce : m.nonce = some k.nonce
  range : k.nonce - k.start < 2 ^ (k.height - 1)
  which : ∃ choice, a.q.purpose = .tx k.nonce choice ∧ choice.val = k.index % 2

theorem confined (changed : base (expose e k) d s m a ≠ base e d s m a) :
    Scope k e d s m a := by
  have yes := (gained changed).1
  obtain ⟨chain,account,nonce,hash,era⟩ := binding yes
  cases live : (s.ledger.current.base.book a.group).get a.q.id with
  | none => simp [base,Reconcile.accepts,Local.accepts,live] at yes
  | some pair =>
    rcases pair with ⟨⟨key,rights⟩,stamp⟩
    obtain ⟨rfl,hp,ha⟩ := uses_active yes (k := ⟨key,rights⟩) live
    cases key with
    | reusable _ _ =>
      simp only [base,Reconcile.accepts,Local.accepts,live,Flat.check] at changed
      exact False.elim (changed rfl)
    | wots v root start height =>
      cases purpose : a.q.purpose with
      | msg => simp [base,Reconcile.accepts,Local.accepts,live,Flat.check,purpose] at yes
      | tx n choice =>
        have eq : Id.mk d ⟨a.era,a.group,a.q.id,a.stamp⟩ a.q.account v root start height
            ((n - start) * 2 + choice.val) = k ∧ a.q.gen = a.stamp.writes.length := by
          apply Classical.byContradiction
          intro no
          simp only [base,Reconcile.accepts,Local.accepts,live,Flat.check,purpose,
            rules,checks,checkKey,expose,decide_eq_false no,Bool.false_or] at changed
          exact changed rfl
        obtain ⟨rfl,gen⟩ := eq
        simp only [base,Reconcile.accepts,Local.accepts,live,Flat.check,purpose,
          Bool.and_eq_true,decide_eq_true_eq] at yes
        obtain ⟨low,high⟩ := yes.2.2.2.1
        rw [purpose] at nonce
        refine ⟨rfl,chain,account.symm,account,rfl,era,gen,ha,⟨rights,live,hp⟩,hash,?_,?_,?_⟩
        · simp only [Id.nonce,← nonce,nonceOf,Option.some.injEq]; omega
        · simp only [Id.nonce]; omega
        · refine ⟨choice,?_,?_⟩
          · simp only [Id.nonce,purpose,Purpose.tx.injEq]; exact ⟨by omega,trivial⟩
          · dsimp; omega

theorem same_messages (msg : m.nonce = none) :
    base (expose e k) d s m a = base e d s m a := by
  apply Classical.byContradiction
  intro changed
  have hn := (confined changed).nonce
  rw [msg] at hn
  contradiction

theorem cleared (gone : Reconcile.Dead k.registration s.ledger.current.base)
    (later : Agile.Run d s u) :
    base (expose e k) d u m a = base e d u m a := by
  apply Classical.byContradiction
  intro changed
  have sc := confined changed
  obtain ⟨_,live,_⟩ := sc.enrolled
  exact (gone.later (core_run later)).absent sc.era _ live

/-- Deletion or replacement ends the previous registration, even when
the new row uses the same root and start nonce. -/
theorem replaced {p : Local.Packet} {era : Reconcile.Plan} {prior : Local.Group}
    {next : Option Credential} {old : Credential}
    (current : k.registration.prior = s.ledger.current.base.era)
    (live : (s.ledger.current.base.book k.registration.group).get k.registration.row =
      some (old,k.registration.stamp))
    (ok : Agile.step e d s (.edit era p) r = some t)
    (target : p.req.target = k.registration.group)
    (write : p.req.op = .set prior k.registration.row next)
    (later : Agile.Run d t u) :
    base (expose f k) d u m a = base f d u m a :=
  cleared (Reconcile.after_write current live (core_edit ok) target write) later

theorem group_retired {p : Local.Packet} {epoch : Nat}
    (ok : Agile.step e d s (.edit k.registration.prior p) r = some t)
    (target : p.req.target = k.registration.group) (retire : p.req.op = .retire epoch)
    (old : k.registration.stamp.epoch ≤ epoch) (later : Agile.Run d t u) :
    base (expose f k) d u m a = base f d u m a := by
  obtain ⟨before,after,edit⟩ := Reconcile.edit_ok (core_edit ok)
  apply cleared _ later
  refine Or.inr ⟨(after.trans before).symm,Or.inl ?_⟩
  rw [← target,Local.written edit,retire]
  exact Nat.lt_succ_of_le old

theorem reset {c : Reconcile.Consent} {x y : Sig}
    (ok : Agile.step e d s (.reset c x y) r = some t)
    (old : k.registration.prior.height ≤ s.ledger.current.base.era.height)
    (later : Agile.Run d t u) :
    base (expose f k) d u m a = base f d u m a := by
  obtain ⟨_,_,_,_,higher,next,_⟩ := Reconcile.authorized (core_reset ok)
  apply cleared _ later
  left
  rw [next]
  exact Nat.lt_of_le_of_lt old higher

theorem profile_retired (off : s.catalog (.oneTime k.verifier) = .retired)
    (later : Agile.Run d s u) :
    base (expose e k) d u m a = base e d u m a := by
  apply Classical.byContradiction
  intro changed
  have on := (confined changed).enabled
  simp [active,permanent later off] at on

end Flat.Safe.Leaf
