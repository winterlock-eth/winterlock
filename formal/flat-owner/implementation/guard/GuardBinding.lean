import FlatV.GuardRecords

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000

/-- Raw evidence need not decode to any semantic Stamp.Item. As in
Stamp.Bad, compare the actual and alleged paths locally and include a
nonempty prefix colliding with the empty sentinel. Here each comparison
uses the actual three supplied words, even for an invented context. -/
def Bad : List Link → List Link → Prop
  | [], [] => False
  | [], b :: bs => bind (digest bs) b = 0
  | a :: as, [] => bind (digest as) a = 0
  | a :: as, b :: bs =>
    (bind (digest as) a = bind (digest bs) b ∧ (a ≠ b ∨ digest as ≠ digest bs)) ∨ Bad as bs

variable {xs ys : List Link} {opening : Stamp.Opening} {s : Sevm}
    {plans : Nat → Nat} {cap : Nat} {allow : Allow} {profile stamp : Word}
    {bs : Bytes} {filter : Agile.Filter}

theorem binding (same : digest xs = digest ys) (safe : ¬ Bad xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => exact False.elim (safe same.symm)
  | cons x tail ih =>
    cases ys with
    | nil => exact False.elim (safe same)
    | cons y rest =>
      have hd : x = y := Classical.byContradiction (fun h => safe (.inl ⟨same,.inl h⟩))
      have tl : digest tail = digest rest :=
        Classical.byContradiction (fun h => safe (.inl ⟨same,.inr h⟩))
      rw [hd,ih tl (fun h => safe (.inr h))]

theorem oldest (xs : List Link) : xs.reverse.foldl bind 0 = digest xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    rfl

/-- The policy dictionary need agree only on facts in the actual path.
In particular an omitted second fact may never stand for a zero hash. -/
def Agrees (allow : Allow) (filter : Agile.Filter) (f : Fact) :=
  key f ≠ 0 ∧ allow (key f) = filter.allow f

private theorem agrees_link {i : Stamp.Item} (shape : Shape i.facts)
    (agrees : ∀ f ∈ i.facts, Agrees allow filter f) :
    allowed allow (link s plans i) = i.facts.all filter.allow ∧
    i.facts.length = 1 + (if (link s plans i).acceptance ≠ 0 then 1 else 0) := by
  rcases i with ⟨child,head,facts⟩
  change Shape facts at shape
  change ∀ f ∈ facts, Agrees allow filter f at agrees
  cases shape <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Agrees] at agrees
  all_goals
    simp only [allowed,link,List.head?_cons,Option.map_some,Option.getD_some,
      List.getElem?_cons_succ,List.getElem?_nil,Option.map_none,Option.getD_none,
      List.getElem?_cons_zero,List.all_cons,List.all_nil,Bool.and_true]
    simp_all

theorem agrees_all (shape : Shapes opening)
    (agrees : ∀ f ∈ Stamp.facts opening, Agrees allow filter f) :
    (opening.map (link s plans)).all (allowed allow) = (Stamp.facts opening).all filter.allow := by
  induction opening with
  | nil => rfl
  | cons i rest ih =>
    change ∀ f ∈ i.facts ++ Stamp.facts rest, Agrees allow filter f at agrees
    change _ = (i.facts ++ Stamp.facts rest).all filter.allow
    rw [List.map_cons,List.all_cons,List.all_append,
      (agrees_link (shape i (by simp)) (fun f h => agrees f (List.mem_append_left _ h))).1,
      ih (fun a ha => shape a (List.mem_cons_of_mem _ ha))
        (fun f h => agrees f (List.mem_append_right _ h))]

/-- A second fact is counted exactly when the corresponding third
word on the wire is nonzero. The transaction fact is checked separately. -/
theorem exact_count (shape : Shapes opening)
    (agrees : ∀ f ∈ Stamp.facts opening, Agrees allow filter f) :
    (Stamp.facts opening).length = opening.length +
      (opening.map (link s plans)).countP (fun l => decide (l.acceptance ≠ 0)) := by
  induction opening with
  | nil => rfl
  | cons i rest ih =>
    change ∀ f ∈ i.facts ++ Stamp.facts rest, Agrees allow filter f at agrees
    have size := (agrees_link (s := s) (plans := plans) (shape i (by simp))
      (fun f h => agrees f (List.mem_append_left _ h))).2
    change (i.facts ++ Stamp.facts rest).length = _
    rw [List.length_append,size,List.length_cons,List.map_cons,List.countP_cons,
      ih (fun a ha => shape a (List.mem_cons_of_mem _ ha))
        (fun f h => agrees f (List.mem_append_right _ h))]
    simp only [decide_eq_true_eq]
    omega

/-- At most one comparison against the path decoded from this evidence. -/
def Safe (actual : List Link) (cap : Nat) (bs : Bytes) :=
  ∀ given, decode cap bs = some given → ¬ Bad actual given.reverse

theorem authenticated (positive : 0 < cap)
    (yes : preview allow cap profile stamp bs = some true)
    (shape : Shapes opening) (stored : stamp = Stamp.digest (Edit.mix s plans) opening)
    (safe : Safe (opening.map (link s plans)) cap bs) :
    let actual := opening.map (link s plans)
    bs = encode actual.reverse ∧ opening.length ≤ cap ∧ actual.all (allowed allow) = true ∧
      Nonzero 0 actual.reverse := by
  obtain ⟨_,_,ls,bytes,size,nonempty,enabled,nonzero,last⟩ := (history_iff positive).mp yes
  have decoded := decode_iff.mpr ⟨bytes,size,.inr nonempty⟩
  have same : digest (opening.map (link s plans)) = digest ls.reverse := by
    rw [digest_eq shape,← stored,← oldest,List.reverse_reverse,last]
  have eq := binding same (safe ls decoded)
  have length := congrArg List.length eq
  simp only [List.length_map,List.length_reverse] at length
  dsimp only
  rw [eq,List.reverse_reverse,List.all_reverse]
  exact ⟨bytes,by omega,enabled,nonzero⟩

end Blanc.Lift.FlatSafeOwner.Guard
