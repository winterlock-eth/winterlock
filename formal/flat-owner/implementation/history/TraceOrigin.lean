import Flat.Agile.Lifetime

/-!
Authorization paths for the rows that can still be read. Each signature is
interpreted at its own pre-state. An old issuer can disappear after a grant.
No proof of possession is required for a one-time tree.
-/
namespace Flat.Agile.Provenance
set_option autoImplicit false
open Policy

abbrev Evidence := State → Key → Statement → Sig → Prop

def issuer (p : Local.Packet) : Row := ⟨p.req.source,p.req.actor⟩
def releasing (c : Reconcile.Consent) : Row := ⟨c.group,c.id⟩
def home (p : Reconcile.Plan) : Row := ⟨p.group,p.id⟩
def managerKey (p : Reconcile.Plan) : Credential :=
  ⟨p.key,{ manage := true, rotateSelf := true }⟩
def firstStamp (p : Reconcile.Plan) := (Reconcile.clean p).book p.group

/-- Only the checked signatures that introduce a credential. The operation
selects the exact statement, signer and signature. -/
inductive Needed (d : Domain) (s : State) : Action → Key → Statement → Sig → Prop where
  | issue {era p k g i after} :
      p.req.op = .set g i (some after) →
      row s (issuer p) = some (k,p.req.registration) →
      Needed d s (.edit era p) k.key (.edit d era p.req) p.sig
  | possess {era p g i v pk rights} :
      p.req.op = .set g i (some ⟨.reusable v pk,rights⟩) →
      Needed d s (.edit era p) (.reusable v pk) (.possession d era p.req) p.accept
  | release {c x y k stamp} :
      row s (releasing c) = some (k,stamp) →
      Needed d s (.reset c x y) k.key (.reset .release c) x
  | accept {c x y} :
      Needed d s (.reset c x y) c.next.key (.reset .accept c) y

def Pins (E : Evidence) (d : Domain) (s : State) (e : Env) (a : Action) : Prop :=
  ∀ k m sig, Needed d s a k m sig → e.verify k m sig = true → E s k m sig

inductive History (E : Evidence) (d : Domain) (first : Reconcile.Plan) : State → Prop where
  | initial : History E d first (Agile.initial first)
  | next {s t e a survivor} : History E d first s →
      step e d s a survivor = some t → Pins E d s e a → History E d first t

/-- An installation binds the complete new credential and location, the old
destination group, and the registration of an authorized issuer. -/
structure Grant (E : Evidence) (d : Domain) (s : State) (era : Reconcile.Plan)
    (r : Row) (k : Credential) (g : Local.Group) (actor : Credential) (p : Local.Packet) : Prop where
  applied : ∃ e survivor t, step e d s (.edit era p) survivor = some t
  current : era = s.ledger.current.base.era
  target : p.req.target = r.group
  op : p.req.op = .set (s.ledger.current.base.book r.group) r.id (some k)
  stamp : g = Local.result p.req.op
  source : row s (issuer p) = some (actor,p.req.registration)
  allowed : Local.permission actor p.req = true
  signed : E s actor.key (.edit d era p.req) p.sig
  possession : ∀ v pk, k.key = .reusable v pk →
    E s k.key (.possession d era p.req) p.accept

structure Reset (E : Evidence) (d : Domain) (s : State) (c : Reconcile.Consent)
    (actor : Credential) (g : Local.Group) (x y : Sig) : Prop where
  applied : ∃ e survivor t, step e d s (.reset c x y) survivor = some t
  owner : c.owner = d.owner
  chain : c.chain = d.chain
  prior : c.prior = s.ledger.current.base.era
  head : c.expected = s.ledger.current.base.book c.group
  newer : c.prior.height < c.next.height
  source : row s (releasing c) = some (actor,g)
  allowed : actor.rights.canRelease = true
  changed : actor.key ≠ c.next.key
  release : E s actor.key (.reset .release c) x
  accept : E s c.next.key (.reset .accept c) y

/-- A finite chain back to the unique genesis manager. The intermediate
signers are live when they act, including when a signer replaces itself. -/
inductive Origin (E : Evidence) (d : Domain) (first : Reconcile.Plan) :
    Reconcile.Plan → Row → Credential → Local.Group → Prop where
  | initial : Origin E d first first (home first) (managerKey first) (firstStamp first)
  | grant {s era r k g actor p} :
      History E d first s → Grant E d s era r k g actor p →
      Origin E d first era (issuer p) actor p.req.registration →
      Origin E d first era r k g
  | reset {s c actor g x y} :
      History E d first s → Reset E d s c actor g x y →
      Origin E d first c.prior (releasing c) actor g →
      Origin E d first c.next (home c.next) (managerKey c.next) (firstStamp c.next)

variable {E : Evidence} {d : Domain} {first era : Reconcile.Plan}
  {s t : State} {e : Env} {a : Action} {survivor r : Row} {k actor : Credential}
  {g : Local.Group} {p : Local.Packet} {c : Reconcile.Consent} {x y : Sig}

theorem History.run (h : History E d first s) : Run d (Agile.initial first) s := by
  induction h with
  | initial => exact .refl _
  | next _ ok _ ih => exact .next ih ok

end Flat.Agile.Provenance
