import FlatV.Select

namespace Blanc.Lift.FlatSafeOwner.Routes
open Jaune Blanc Blanc.Lift OwnerEvm Event
set_option autoImplicit false

variable {s : Sevm} {b d : Devm} {z : List Event}

private theorem short_split (t : Trail s b d z) (len : z.length ≤ 1)
    {x y : List Event} (eq : z = x ++ y) : ∃ c, Trail s b c x ∧ Trail s c d y := by
  rw [eq,List.length_append] at len
  by_cases h : x = []
  · subst x
    exact ⟨b,.skip rfl,by rw [eq] at t; exact t⟩
  have pos := List.length_pos_iff.mpr h
  have empty : y = [] := List.length_eq_zero_iff.mp (by omega)
  subst y
  rw [List.append_nil] at eq
  exact ⟨d,eq ▸ t,.skip rfl⟩

theorem Trail.split (t : Trail s b d z) {x y : List Event} (eq : z = x ++ y) :
    ∃ c, Trail s b c x ∧ Trail s c d y := by
  induction t generalizing x y with
  | skip h => exact short_split (.skip h) (by decide) eq
  | store h => exact short_split (.store h) (by decide) eq
  | @call a c k f lookup run =>
    apply short_split (.call lookup run) _ eq
    unfold mark
    split <;> decide
  | join t u ih jh =>
    rcases List.append_eq_append_iff.mp eq with ⟨a,rfl,h⟩|⟨a,h,rfl⟩
    · obtain ⟨c,v,w⟩ := jh h
      exact ⟨c,t.join v,w⟩
    · obtain ⟨c,v,w⟩ := ih h
      exact ⟨c,v,w.join u⟩

/-- A returning execution of the identified helper at the given storage.
This statement intentionally leaves the arguments and memory unspecified. -/
def Returned (s : Sevm) (b : Devm) (f : SFunc) : Prop :=
  ∃ a c, a.getStor = b.getStor ∧ SFunc.Run prog s a f (.returned c)

private theorem Trail.callAt {e : Event} {k : Nat} {f : SFunc}
    (which : ∀ i, e ∈ mark i → i = k) (lookup : prog[k]? = some f)
    (t : Trail s b d z) (ro : write ∉ z) (mem : e ∈ z) : Returned s b f := by
  induction t with
  | skip => contradiction
  | store => simp at ro
  | call hit run =>
    specialize which _ mem
    subst k
    rw [lookup] at hit
    cases hit
    exact ⟨_,_,rfl,run⟩
  | join t _ ih jh =>
    simp only [List.mem_append,not_or] at ro
    rcases List.mem_append.mp mem with left|right
    · exact ih ro.1 left
    obtain ⟨a,c,eq,h⟩ := jh ro.2 right
    exact ⟨a,c,eq.trans (t.readOnly ro.1),h⟩

private theorem shape {n : Nat} (changeSel : n ∈ mutableSelectors) (mem : z ∈ plans n) :
    ∃ x count, z = x ++ finish count ∧ verify ∈ x ∧ write ∉ x ∧ 0 < count := by
  simp only [mutableSelectors,List.mem_cons,List.not_mem_nil,or_false] at changeSel
  rcases changeSel with rfl|rfl|rfl|rfl
  · change z ∈ configure at mem
    simp only [configure,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨[manager,verify],7,rfl,by decide⟩
    · exact ⟨[manager,verify],1,rfl,by decide⟩
  · change z ∈ edit at mem
    simp only [edit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨[allowed,verify],8,rfl,by decide⟩
    · exact ⟨[allowed,verify,valid],12,rfl,by decide⟩
    · exact ⟨[allowed,verify,valid,verify],12,rfl,by decide⟩
  · change z ∈ reset at mem
    simp only [reset,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨[verify,verify],15,rfl,by decide⟩
    · exact ⟨[manager,verify,verify],15,rfl,by decide⟩
  · change z ∈ retire at mem
    simp only [retire,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    exact ⟨[manager,verify],3,rfl,by decide⟩

/-- All four mutators require a returning verification helper on
pre-storage and a returning manager helper on post-storage. They are
separated by a nonempty sequence of SSTORE executions. -/
theorem mutator_checks (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (changeSel : cdw s 0 / 2^224 ∈ mutableSelectors) :
    Returned s b t_1459_c92 ∧ Returned s d t_13a3_c90 ∧
    ∃ n, 0 < n ∧ Trail s b d (stores n) := by
  obtain ⟨z,h,t⟩ := operation_paths image fresh fork run
  obtain ⟨x,n,eq,mem,ro,pos⟩ := shape changeSel h
  obtain ⟨a,before,writes⟩ := t.split eq
  obtain ⟨c,middle,after⟩ := writes.split (show finish n = stores n ++ [manager] from rfl)
  have first : Returned s b t_1459_c92 := before.callAt (e := verify) (k := 92)
    (by intro i; unfold mark; split <;> simp) rfl ro mem
  have last : Returned s c t_13a3_c90 := after.callAt (e := manager) (k := 90)
    (by intro i; unfold mark; split <;> simp) rfl (by decide) (by decide)
  have eq := after.readOnly (by decide)
  obtain ⟨p,q,e,h⟩ := last
  refine ⟨first,⟨p,q,e.trans eq.symm,h⟩,n,pos,?_⟩
  simpa only [List.append_nil] using (middle.before (before.readOnly ro)).join (.skip eq)

end Blanc.Lift.FlatSafeOwner.Routes
#print axioms Blanc.Lift.FlatSafeOwner.Routes.mutator_checks
#eval Blanc.Lift.FlatSafeOwner.Routes.mutableSelectors
