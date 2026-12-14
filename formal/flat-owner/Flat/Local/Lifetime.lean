import Flat.Local.Handover

/-! Any finite sequence of reusable algorithm and key changes on one row.
The same result applies to a manager or to a scoped device. Each current
signer must still be able to authorize its replacement. -/
namespace Flat.Local.Lifetime

structure Slot where
  group : Nat
  id : Nat
  rights : Rights

structure Material where
  verifier : Nat
  pk : Nat

def Material.key (k : Material) := Key.reusable k.verifier k.pk
def entry (s : Slot) (k : Material) : Credential := ⟨k.key,s.rights⟩
def update (s : Slot) (x : Group) (k : Material) := x.put s.id (some (entry s k))
def request (s : Slot) (x stamp : Group) (k : Material) : Request :=
  ⟨s.group,s.id,stamp,s.group,.set x s.id (some (entry s k))⟩

def Ready (w : Rules) (o : Nat) (s : Slot) (x stamp : Group) (k : Material) :
    List Material → Prop
  | [] => True
  | j :: js =>
    (∃ sig, w.authorize k.key o (request s x stamp j) sig = true) ∧
    (∃ proof, w.possess j.key o (request s x stamp j) proof = true) ∧
    Ready w o s (update s x j) (update s x j) j js

def endStamp (s : Slot) (x stamp : Group) : List Material → Group
  | [] => stamp
  | j :: js => js.foldl (update s) (update s x j)

def last (k : Material) : List Material → Material
  | [] => k
  | j :: js => last j js

variable {b t : Book} {w : Rules} {o : Nat} {s : Slot} {k : Material} {stamp : Group}

theorem migrate (ordinary : s.rights.recover = false) (enabled : s.rights.rotateSelf = true)
    (live : (b s.group).get s.id = some (entry s k,stamp)) (ks : List Material)
    (ready : Ready w o s (b s.group) stamp k ks) :
    ∃ t, Run w o b t ∧
      (t s.group).get s.id = some (entry s (last k ks),endStamp s (b s.group) stamp ks) ∧
      (∀ g i, g ≠ s.group ∨ i ≠ s.id → (t g).get i = (b g).get i) := by
  induction ks generalizing b k stamp with
  | nil => exact ⟨_, .refl _, live, fun _ _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨⟨sig,auth⟩,⟨proof,pos⟩,later⟩ := ready
    let p : Packet := ⟨request s (b s.group) stamp j, sig, proof⟩
    let mid := commit b p.req
    have step : applyPacket w o b p = some mid := by
      simp [mid, p, applyPacket, ok, issuer, request, live, expectedState, permission,
        allowed, entry, ordinary, enabled, wellFormed, Material.key, Credential.valid] at auth pos ⊢
      exact ⟨pos,auth⟩
    have now : mid s.group = update s (b s.group) j := written step
    have current : (mid s.group).get s.id = some (entry s j, update s (b s.group) j) := by
      rw [now]; simp [update, Group.get, Group.put, lookup]
    obtain ⟨t,run,final,other⟩ := ih current (by rw [now]; exact later)
    refine ⟨_, Handover.join_runs (.next p (.refl _) step) run, ?_, ?_⟩
    · cases js <;> simpa [endStamp, last, now] using final
    · intro g i h
      rw [other g i h]
      by_cases hg : g = s.group
      · subst g
        rw [now]
        exact get_other _ _ (h.resolve_left (by simp))
      · rw [unchanged step hg]

theorem write_count (s : Slot) (x : Group) (ks : List Material) :
    (ks.foldl (update s) x).writes.length = x.writes.length + ks.length := by
  induction ks generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih]
    simp [update, Group.put]
    omega

/-- After a nonempty migration the old registration cannot be presented
again, even if a key and verifier ID are later repeated. -/
theorem replaced {j : Material} {js : List Material} (old : (b s.group).get s.id =
    some (entry s k,stamp)) {a : Credential}
    (live : (t s.group).get s.id =
      some (a,endStamp s (b s.group) stamp (j :: js)))
    (q : Query) (id : q.id = s.id) (w : Rules) (o chain : Nat) :
    accepts w o chain t s.group stamp q = false := by
  have bound : stamp.writes.length ≤ (b s.group).writes.length := by
    generalize b s.group = x at old ⊢
    rcases x with ⟨epoch,xs⟩
    unfold Group.get at old
    induction xs with
    | nil => contradiction
    | cons p tail ih =>
      rcases p with ⟨i,after⟩
      by_cases hi : s.id = i
      · cases after <;> simp [lookup, hi] at old
        rw [← old.2]; exact Nat.le_refl _
      · simp [lookup, hi] at old
        exact Nat.le_succ_of_le (ih old)
  have ne : endStamp s (b s.group) stamp (j :: js) ≠ stamp := by
    intro he
    have eq := congrArg (fun x : Group => x.writes.length) he
    simp [endStamp, write_count, update, Group.put] at eq
    omega
  simp [accepts,id,live,ne]

/-- Direct signing with the current reusable verifier needs no leaf log.
The account, purpose, registration and scope checks remain in force. -/
theorem direct (live : (t s.group).get s.id = some (entry s k,stamp))
    (q : Query) (id : q.id = s.id) (w : Rules) (o chain : Nat) :
    accepts w o chain t s.group stamp q =
      (decide (q.account.chain = chain ∧ q.gen = stamp.writes.length) &&
       permits s.rights q &&
       (w.approvals s.group stamp).verify k.key
         (.sign o q.id q.gen q.account q.purpose q.hash) q.sig) := by
  simp [accepts, id, live, registration_epoch live, entry, check, Material.key]

end Flat.Local.Lifetime
