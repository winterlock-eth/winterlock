import Flat.External.Route

namespace Flat.External
open Agile Policy

/-- Only the account can choose the authenticator. Each positive answer
must certify inclusion of this exact event on the same canonical history.
Negative answers may include unavailable witnesses. -/
abbrev Auth := Link → Bool
def Sound (j : Journal) (auth : Auth) := ∀ l, auth l = true → l ∈ j
def Available (j : Journal) (auth : Auth) := ∀ l ∈ j, auth l = true

/-- Newest to oldest. A missing parent, an extra record after bootstrap,
a receipt from another row or a failed inclusion proof stops the check. -/
def resolve (auth : Auth) : Option Ref → List Link → Option Path
  | none, [] => some []
  | some i, l :: more =>
    if l.child = i ∧ auth l = true then
      (resolve auth l.parent more).map (l.facts ++ ·)
    else none
  | _, _ => none

variable {j : Journal} {auth : Auth} {s : Agile.State} {p : Reconcile.Plan} {d : Domain}
  {e : Env} {m : Demand} {a : Approval} {f : Report} {links : List Link} {xs : Path}

theorem supported (safe : Sound j auth) {ref : Option Ref}
    (ok : resolve auth ref links = some xs) : Route j ref xs := by
  induction links generalizing xs ref with
  | nil =>
    cases ref <;> simp [resolve] at ok
    cases ok; exact .endAt
  | cons l rest ih =>
    cases ref with
    | none => contradiction
    | some i =>
      simp only [resolve] at ok
      split at ok
      · rename_i h
        obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp ok
        exact .via (safe l h.2) h.1 (ih he)
      · contradiction

theorem obtainable (available : Available j auth) {ref : Option Ref}
    (route : Route j ref xs) : ∃ ls, resolve auth ref ls = some xs := by
  induction route with
  | endAt => exact ⟨[],rfl⟩
  | @via l i xs hl same _ ih =>
    obtain ⟨ls,ok⟩ := ih
    exact ⟨l :: ls,by simp [resolve,same,available l hl,ok]⟩

theorem live_path (run : History d p s j)
    (ok : inspect e d (erase s) m a = some f) :
    ∃ ys, s.ledger.paths a.group a.q.id = some ys ∧ Route j (some f.atRow) ys := by
  unfold inspect at ok
  split at ok
  · obtain ⟨⟨k,stamp⟩,hr,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact complete run _ _ k stamp hr
  · contradiction

theorem authentic (run : History d p s j) (safe : Sound j auth)
    (ok : inspect e d (erase s) m a = some f)
    (presented : resolve auth (some f.atRow) links = some xs) :
    s.ledger.paths a.group a.q.id = some xs := by
  obtain ⟨_,actual,route⟩ := live_path run ok
  rw [actual,unique (immutable run).1 route (supported safe presented)]

def pastAllowed (filter : Filter) (xs : Path) (cap : Nat) :=
  decide (xs.length ≤ cap) && xs.all filter.allow

def test (pol : Policies) (protocol : Boundary.Protocol) (f : Report)
    (history : Option Path) : Bool :=
  Boundary.compatible protocol f.profile && (pol f.account).any fun filter =>
    filter.allow (f.use,f.profile) && match filter.mode with
      | .current => true
      | .history cap => history.any fun facts => pastAllowed filter facts cap

/-- The current-only branch does not access the archive. Decoders must
bound the encoded proof before processing it. -/
def evaluate (pol : Policies) (protocol : Boundary.Protocol) (auth : Auth)
    (f : Report) (links : List Link) : Bool :=
  match pol f.account with
  | none => false
  | some filter =>
    Boundary.compatible protocol f.profile && filter.allow (f.use,f.profile) &&
      match filter.mode with
      | .current => links.isEmpty
      | .history cap => (resolve auth (some f.atRow) links).any fun facts =>
          pastAllowed filter facts cap

def accept (pol : Policies) (protocol : Boundary.Protocol) (auth : Auth) (e : Env)
    (d : Domain) (s : Core) (m : Demand) (a : Approval) (links : List Link) :=
  (inspect e d s m a).any (fun report => evaluate pol protocol auth report links)

/-- Oracle comparison with access to the actual lists of the old model. -/
def reference (pol : Policies) (protocol : Boundary.Protocol) (e : Env)
    (d : Domain) (s : Agile.State) (m : Demand) (a : Approval) :=
  (inspect e d (erase s) m a).any fun report =>
    test pol protocol report (s.ledger.paths a.group a.q.id)

variable {pol : Policies} {protocol : Boundary.Protocol}

theorem no_false_positive (run : History d p s j) (safe : Sound j auth)
    (ok : accept pol protocol auth e d (erase s) m a links = true) :
    reference pol protocol e d s m a = true := by
  cases hi : inspect e d (erase s) m a with
  | none => simp [accept,hi] at ok
  | some report =>
    cases hp : pol report.account with
    | none => simp [accept,hi,evaluate,hp] at ok
    | some filter =>
      cases mode : filter.mode with
      | current =>
        simp only [accept,hi,evaluate,hp,mode,Option.any_some,Bool.and_eq_true] at ok
        simpa [reference,hi,test,hp,mode] using ok.1
      | history cap =>
        cases hr : resolve auth (some report.atRow) links with
        | none => simp [accept,hi,evaluate,hp,mode,hr] at ok
        | some facts =>
          have actual := authentic run safe hi hr
          simpa [reference,hi,test,hp,mode,actual,accept,evaluate,hr,Bool.and_assoc] using ok

/-- A witness exists whenever the historical rule allows this request
and the actual receipts can be obtained. Unrelated receipts are unused. -/
theorem can_present (run : History d p s j) (available : Available j auth)
    (yes : reference pol protocol e d s m a = true) :
    ∃ ls, accept pol protocol auth e d (erase s) m a ls = true := by
  cases hi : inspect e d (erase s) m a with
  | none => simp [reference,hi] at yes
  | some report =>
    cases hp : pol report.account with
    | none => simp [reference,hi,test,hp] at yes
    | some filter =>
      cases mode : filter.mode with
      | current =>
        exact ⟨[],by simpa [reference,hi,test,hp,mode,accept,evaluate] using yes⟩
      | history cap =>
        obtain ⟨_,actual,route⟩ := live_path run hi
        obtain ⟨ls,hr⟩ := obtainable available route
        exact ⟨ls,by simpa [reference,hi,test,hp,mode,actual,accept,evaluate,hr,Bool.and_assoc] using yes⟩

end Flat.External
