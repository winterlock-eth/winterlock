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
    ∃ x count, z = x ++ finish count ∧ verify ∈ x ∧ current ∈ x ∧ write ∉ x ∧ 0 < count := by
  simp only [mutableSelectors,List.mem_cons,List.not_mem_nil,or_false] at changeSel
  rcases changeSel with rfl|rfl|rfl|rfl
  · change z ∈ configure at mem
    simp only [configure,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨[manager,current,verify],7,rfl,by decide⟩
    · exact ⟨[manager,current,verify],1,rfl,by decide⟩
  · change z ∈ edit at mem
    simp only [edit,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨[current,allowed,verify],9,rfl,by decide⟩
    · exact ⟨[current,allowed,verify],8,rfl,by decide⟩
    · exact ⟨[current,allowed,verify,valid],9,rfl,by decide⟩
    · exact ⟨[current,allowed,verify,valid],8,rfl,by decide⟩
    · exact ⟨[current,allowed,verify,valid,verify],9,rfl,by decide⟩
    · exact ⟨[current,allowed,verify,valid,verify],8,rfl,by decide⟩
  · change z ∈ reset at mem
    simp only [reset,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨[current,current,verify,verify],12,rfl,by decide⟩
    · exact ⟨[current,current,verify,verify],11,rfl,by decide⟩
    · exact ⟨[current,current,manager,verify,verify],12,rfl,by decide⟩
    · exact ⟨[current,current,manager,verify,verify],11,rfl,by decide⟩
  · change z ∈ retire at mem
    simp only [retire,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl
    exact ⟨[manager,current,verify],2,rfl,by decide⟩

/-- The deadline helper (`_current`, `if (block.timestamp > deadline) revert
Expired()`) returns only when the block time is at most the low 64 bits of its
argument. It pops the argument and keeps the storage. -/
theorem deadline_check {M : Mem} {G deadline : Nat} {tag : B256} {S : List B256}
    (run : SFunc.Run prog s (St b (Nat.toB256 deadline :: tag :: S) M G) t_16b2_c168 (.returned d)) :
    s.benvStat.time.toNat ≤ deadline % 2^64 ∧ ∃ g, d = St b S M g := by
  have p := run.cut
  ow at p
  -- TIMESTAMP is not among the walker's instructions: invert it by hand.
  replace p := ric_next p
  obtain ⟨_, hd, p⟩ := p
  obtain ⟨_, rfl⟩ := ri_timestamp hd
  clear hd
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  refine ⟨?_, ?_⟩
  · rw [← toB256_toNat s.benvStat.time] at h
    onorm at h
    rw [Nat.land_comm, and_64] at h
    have := B256.toNat_lt s.benvStat.time
    omega
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_, rfl⟩

/-- All four mutators require a returning deadline check and a returning
verification helper on pre-storage, and a returning manager helper on
post-storage. They are separated by a nonempty sequence of SSTORE executions. -/
theorem mutator_checks (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (changeSel : cdw s 0 / 2^224 ∈ mutableSelectors) :
    Returned s b t_16b2_c168 ∧ Returned s b t_172d_c122 ∧ Returned s d t_164d_c119 ∧
    ∃ n, 0 < n ∧ Trail s b d (stores n) := by
  obtain ⟨z,h,t⟩ := operation_paths image fresh fork run
  obtain ⟨x,n,eq,mem,due,ro,pos⟩ := shape changeSel h
  obtain ⟨a,before,writes⟩ := t.split eq
  obtain ⟨c,middle,after⟩ := writes.split (show finish n = stores n ++ [manager] from rfl)
  have expiry : Returned s b t_16b2_c168 := before.callAt (e := current) (k := 168)
    (by intro i; unfold mark; split <;> simp) rfl ro due
  have first : Returned s b t_172d_c122 := before.callAt (e := verify) (k := 122)
    (by intro i; unfold mark; split <;> simp) rfl ro mem
  have last : Returned s c t_164d_c119 := after.callAt (e := manager) (k := 119)
    (by intro i; unfold mark; split <;> simp) rfl (by decide) (by decide)
  have eq := after.readOnly (by decide)
  obtain ⟨p,q,e,h⟩ := last
  refine ⟨expiry,first,⟨p,q,e.trans eq.symm,h⟩,n,pos,?_⟩
  simpa only [List.append_nil] using (middle.before (before.readOnly ro)).join (.skip eq)

end Blanc.Lift.FlatSafeOwner.Routes
#print axioms Blanc.Lift.FlatSafeOwner.Routes.mutator_checks
#print axioms Blanc.Lift.FlatSafeOwner.Routes.deadline_check
#eval Blanc.Lift.FlatSafeOwner.Routes.mutableSelectors
