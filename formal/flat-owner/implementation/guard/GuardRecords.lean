import FlatV.EditOpening
import FlatV.GuardPreview

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Only these fact lists occur in a committed registration. -/
inductive Shape : Path → Prop where
  | start (v : Scheme) : Shape [(.bootstrap,v)]
  | grant (v : Scheme) : Shape [(.grant,v)]
  | possess (v w : Scheme) : Shape [(.grant,v),(.possession,w)]
  | reset (v w : Scheme) : Shape [(.release,v),(.acceptance,w)]

variable {s : Sevm} {plans : Nat → Nat} {j : External.Journal} {m : Agile.State}
    {d : Agile.Domain} {p : Reconcile.Plan} {l : External.Link} {xs : Stamp.Opening}
    {heads : Stamp.Heads} {ref : Option External.Ref}

private theorem emitted {a : Agile.Action}
    (event : External.emitted d (External.erase m) a = some l) : Shape l.facts := by
  cases a with
  | configure => contradiction
  | reset c x y =>
    obtain ⟨⟨k,g⟩,_,rfl⟩ := Option.map_eq_some_iff.mp event
    exact .reset _ _
  | edit era packet =>
    cases hop : packet.req.op with
    | retire => simp [External.emitted,hop] at event
    | set x i next =>
      cases next with
      | none => simp [External.emitted,hop] at event
      | some child =>
        simp only [External.emitted,hop,External.issue] at event
        obtain ⟨⟨k,g⟩,_,rfl⟩ := Option.map_eq_some_iff.mp event
        change Shape ((.grant,scheme k.key) :: Policy.possession child)
        unfold Policy.possession
        cases child.key
        · exact .possess _ _
        · exact .grant _

theorem journal_shape (run : External.History d p m j) : ∀ l ∈ j, Shape l.facts := by
  induction run with
  | start =>
    intro l mem
    obtain rfl := List.mem_singleton.mp mem
    exact .start _
  | @next m t e a r j _ _ ih =>
    cases event : External.emitted d (External.erase m) a with
    | none => exact ih
    | some link =>
      intro l mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact emitted event
      · exact ih l old

def Shapes (xs : Stamp.Opening) := ∀ i ∈ xs, Shape i.facts

theorem shapes (run : External.History d p m j) (c : Stamp.Chain j heads ref xs) :
    Shapes xs := by
  induction c with
  | start => simp [Shapes]
  | next mem _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | tail
    · exact journal_shape run _ mem
    · exact ih i tail

/-- Claims and recovery have no Solidity registration role. The shape
proof above rules them out on every journal path. -/
def key : Fact → Word
  | (.bootstrap,v) => fact 0 (Agile.ident v)
  | (.grant,v) => fact 1 (Agile.ident v)
  | (.possession,v) => fact 2 (Agile.ident v)
  | (.release,v) => fact 3 (Agile.ident v)
  | (.acceptance,v) => fact 4 (Agile.ident v)
  | (.transaction,v) => fact 5 (Agile.ident v)
  | (.message,v) => fact 6 (Agile.ident v)
  | _ => 0

/-- Each reference denotes its actual committed installation. A single
clock function supplies the block for both roles recorded in that link. -/
abbrev Heights := External.Ref → Word

def link (s : Sevm) (plans : Nat → Nat) (heights : Heights) (i : Stamp.Item) : Link :=
  let r := i.child
  let context := Edit.contextHash (domainWord s (plans r.era)) (rowId ⟨r.group,r.id⟩)
    i.head.val r.epoch r.index
  ⟨⟨context,Hk_lt _⟩, (i.facts.head?.map key).getD 0,
    (i.facts[1]?.map key).getD 0, heights r⟩

def digest (ls : List Link) := ls.foldr (fun l prior => step prior l) 0

theorem digest_eq {heights : Heights} (shape : Shapes xs) :
    (digest (xs.map (link s plans heights))).stamp = Stamp.digest (Edit.mix s plans) xs := by
  induction xs with
  | nil => rfl
  | cons i tail ih =>
    have h := shape i (by simp)
    change bind (digest (tail.map (link s plans heights))).stamp (link s plans heights i) =
      Edit.mix s plans (Stamp.digest (Edit.mix s plans) tail) i
    rw [ih (fun a ha => shape a (List.mem_cons_of_mem _ ha))]
    rcases i with ⟨child,head,facts⟩
    change Shape facts at h
    cases h <;> rfl

theorem count (shape : Shapes xs) :
    xs.length ≤ (Stamp.facts xs).length ∧ (Stamp.facts xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => decide
  | cons i tail ih =>
    have h := shape i (by simp)
    have size : i.facts.length = 1 ∨ i.facts.length = 2 := by
      generalize i.facts = path at h ⊢
      cases h <;> simp
    have old := ih (fun a ha => shape a (List.mem_cons_of_mem _ ha))
    change _ ≤ (i.facts ++ Stamp.facts tail).length ∧ (i.facts ++ Stamp.facts tail).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

end Blanc.Lift.FlatSafeOwner.Guard
