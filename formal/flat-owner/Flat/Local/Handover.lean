import Flat.Local.Limits

/-! Cooperative reconciliation using only ordinary set and retire packets.
Each branch must have a willing manager, an available successor, and time to
finish the sequence without interference. No reset domain is assumed. -/
namespace Flat.Local.Handover

def blank : Group := ⟨0, []⟩
def Bounded (b : Book) (n : Nat) := ∀ j, n ≤ j → b j = blank

structure Destination where
  group : Nat
  id : Nat
  verifier : Nat
  pk : Nat

def Destination.manager (d : Destination) : Credential :=
  ⟨.reusable d.verifier d.pk, {manage := true, rotateSelf := true}⟩

def Destination.stamp (d : Destination) := blank.put d.id (some d.manager)
def grant (d : Destination) (g i : Nat) (stamp : Group) : Request :=
  ⟨g,i,stamp,d.group,.set blank d.id (some d.manager)⟩
def cut (d : Destination) (g e : Nat) : Request :=
  ⟨d.group,d.id,d.stamp,g,.retire e⟩

def WillInstall (w : Rules) (o : Nat) (b : Book) (d : Destination) : Prop :=
  ∃ g i a stamp sig accept, (b g).get i = some (a,stamp) ∧ a.rights.manage = true ∧
    w.authorize a.key o (grant d g i stamp) sig = true ∧
    w.possess d.manager.key o (grant d g i stamp) accept = true

/-- Only the finite range of retirements needed for the planned sweep. -/
def WillClear (w : Rules) (o : Nat) (b : Book) (d : Destination) (limit : Nat → Nat) :=
  ∀ g, g < d.group → 0 < limit g → ∀ e, (b g).epoch ≤ e → e < limit g →
    ∃ sig, w.authorize d.manager.key o (cut d g e) sig = true

variable {b t u : Book} {w : Rules} {o n : Nat} {d : Destination}

theorem finite_history {g i v pk : Nat} (run : Run w o (bootstrap g i v pk) b) :
    ∃ n, Bounded b n := by
  induction run with
  | refl =>
    refine ⟨g+1, fun j hj => ?_⟩
    simp [bootstrap, show j ≠ g by omega, blank]
  | next p _ h ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max k (p.req.target + 1), fun j hj => ?_⟩
    rw [unchanged h (show j ≠ p.req.target by omega)]
    exact hk j (by omega)

theorem join_runs (h : Run w o b t) (f : Run w o t u) : Run w o b u := by
  induction f with
  | refl => exact h
  | next p _ h' ih => exact .next p ih h'

theorem add_manager (free : b d.group = blank) (consent : WillInstall w o b d) :
    ∃ t, Run w o b t ∧ t d.group = d.stamp ∧ ∀ j, j ≠ d.group → t j = b j := by
  obtain ⟨g,i,a,x,sig,accept,live,hm,auth,pos⟩ := consent
  have ne : g ≠ d.group := by
    intro eq
    rw [eq, free] at live
    contradiction
  let p : Packet := ⟨grant d g i x, sig, accept⟩
  have step : applyPacket w o b p = some (commit b p.req) := by
    simp [p, applyPacket, ok, issuer, grant, live, expectedState, free, permission, ne,
      hm, wellFormed, Destination.manager, Credential.valid] at *
    <;> simp_all
  exact ⟨_, .next p (.refl _) step, written step, fun _ hj => unchanged step hj⟩

theorem clear_one {b : Book} {g limit : Nat} (lt : g < d.group) (live : b d.group = d.stamp)
    (increase : (b g).epoch < limit)
    (sign : ∀ e, (b g).epoch ≤ e → e < limit →
      ∃ sig, w.authorize d.manager.key o (cut d g e) sig = true) :
    ∃ t, Run w o b t ∧ t g = ⟨limit,[]⟩ ∧ ∀ j, j ≠ g → t j = b j := by
  obtain ⟨sig, signed⟩ := sign _ (Nat.le_refl _) increase
  let p : Packet := ⟨cut d g (b g).epoch, sig, []⟩
  let mid := commit b p.req
  have step : applyPacket w o b p = some mid := by
    have row : (b d.group).get d.id = some (d.manager,d.stamp) := by
      rw [live]; simp [Destination.stamp, Group.get, Group.put, lookup]
    have hm : d.manager.rights.manage = true := rfl
    simp [mid, p, applyPacket, ok, issuer, cut, row, expectedState, permission,
      Nat.ne_of_gt lt, hm, wellFormed] at signed ⊢
    exact signed
  have first : Run w o b mid := .next p (.refl _) step
  have now : mid g = ⟨(b g).epoch + 1, []⟩ := written step
  have rest : ∀ j, j ≠ g → mid j = b j := fun _ h => unchanged step h
  by_cases done : limit = (b g).epoch + 1
  · rw [done]; exact ⟨_, first, now, rest⟩
  have more : (mid g).epoch < limit := by rw [now]; dsimp; omega
  obtain ⟨t,run,final,other⟩ := clear_one (b := mid) lt ((rest _ (Nat.ne_of_gt lt)).trans live)
    more (fun e he => sign e (by rw [now] at he; dsimp at he; omega))
  exact ⟨_, join_runs first run, final, fun j h => (other j h).trans (rest j h)⟩
termination_by limit - (b g).epoch
decreasing_by simp [commit, cut, result]; omega

/-- Zero means both branches have a pristine group. No packet is needed. -/
def aim (b t : Book) (g : Nat) : Nat :=
  if b g = blank ∧ t g = blank then 0 else max (b g).epoch (t g).epoch + 1

def common (d : Destination) (limit : Nat → Nat) : Book :=
  fun j => if j = d.group then d.stamp else ⟨limit j, []⟩

theorem sweep {limit : Nat → Nat} (live : b d.group = d.stamp)
    (bound : n ≤ d.group)
    (go : ∀ g, g < n → (b g = blank ∧ limit g = 0) ∨ (b g).epoch < limit g)
    (sign : WillClear w o b d limit) :
    ∃ t, Run w o b t ∧ (∀ j, j < n → t j = ⟨limit j,[]⟩) ∧
      ∀ j, n ≤ j → t j = b j := by
  induction n with
  | zero => exact ⟨b, .refl _, fun _ h => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨mid, run, done, rest⟩ := ih (by omega) (fun g hg => go g (by omega))
    have same := rest k (by omega)
    have next : ∃ t, Run w o mid t ∧ t k = ⟨limit k, []⟩ ∧ ∀ j, j ≠ k → t j = mid j := by
      rcases go k (by omega) with ⟨empty,zero⟩ | rise
      · exact ⟨mid, .refl _, by rw [same, empty, zero]; rfl, fun _ _ => rfl⟩
      · apply clear_one (d := d) (by omega) ((rest _ (by omega)).trans live) (by rw [same]; exact rise)
        rw [same]
        exact sign k (by omega) (by omega)
    obtain ⟨t,run',last,others⟩ := next
    refine ⟨t, join_runs run run', ?_, fun j h => (others j (by omega)).trans (rest j (by omega))⟩
    intro j h
    by_cases hj : j = k
    · exact hj.symm ▸ last
    · exact (others j hj).trans (done j (by omega))

theorem arrive {limit : Nat → Nat} (high : ∀ j, d.group < j → limit j = 0) (bound : Bounded b d.group)
    (go : ∀ g, g < d.group → (b g = blank ∧ limit g = 0) ∨ (b g).epoch < limit g)
    (consent : WillInstall w o b d) (sign : WillClear w o b d limit) :
    Run w o b (common d limit) := by
  obtain ⟨mid,run,live,rest⟩ := add_manager (bound _ (Nat.le_refl _)) consent
  have step : WillClear w o mid d limit := by
    intro g hg
    rw [rest g (by omega)]
    exact sign g hg
  obtain ⟨t,run',done,other⟩ := sweep live (Nat.le_refl _) (by
    intro g hg
    rw [rest g (by omega)]
    exact go g hg) step
  have eq : t = common d limit := by
    funext j
    unfold common
    split
    · rename_i h
      subst j
      exact (other _ (Nat.le_refl _)).trans live
    · by_cases hj : j < d.group
      · exact done j hj
      · rw [other _ (by omega), rest _ (by omega), bound _ (by omega)]
        rw [high _ (by omega)]; rfl
  exact eq ▸ join_runs run run'

theorem fresh_group {w' : Rules} {g i v pk : Nat}
    (a : Run w o (bootstrap g i v pk) b) (z : Run w' o (bootstrap g i v pk) t) :
    ∃ n, Bounded b n ∧ Bounded t n := by
  obtain ⟨j, hj⟩ := finite_history a
  obtain ⟨k, hk⟩ := finite_history z
  exact ⟨max j k, fun l h => hj l (by omega), fun l h => hk l (by omega)⟩

/-- Each branch can use different issuer credentials. The same successor
and a finite inventory of non-pristine groups suffice for exact convergence. -/
theorem reunite {w' : Rules} (left : Bounded b d.group) (right : Bounded t d.group)
    (a : WillInstall w o b d) (z : WillInstall w' o t d)
    (ca : WillClear w o b d (aim b t)) (cz : WillClear w' o t d (aim b t)) :
    Run w o b (common d (aim b t)) ∧ Run w' o t (common d (aim b t)) := by
  have above : ∀ j, d.group < j → aim b t j = 0 := by
    intro j h
    simp [aim, left _ (by omega : d.group ≤ j), right _ (by omega : d.group ≤ j)]
  constructor
  · apply arrive above left _ a ca
    intro j _
    unfold aim
    split
    · exact .inl ⟨(by assumption : b j = blank ∧ t j = blank).1, rfl⟩
    · right; omega
  · apply arrive above right _ z cz
    intro j _
    unfold aim
    split
    · exact .inl ⟨(by assumption : b j = blank ∧ t j = blank).2, rfl⟩
    · right; omega

theorem only_successor {limit : Nat → Nat} {g i : Nat} {a : Credential} {x : Group}
    (live : (common d limit g).get i = some (a,x)) :
    g = d.group ∧ i = d.id ∧ a = d.manager ∧ x = d.stamp := by
  by_cases hg : g = d.group
  · by_cases hi : i = d.id
    · simp [common, hg, hi, Destination.stamp, Group.get, Group.put, lookup] at live
      exact ⟨hg,hi,live.1.symm,live.2.symm⟩
    · simp [common, hg, hi, Destination.stamp, Group.get, Group.put, lookup, blank] at live
  · simp [common, hg, Group.get, lookup] at live

/-- One step can only change its target. Omitting any live group from a
recovery sequence preserves all its previous registrations. -/
theorem omitted {g : Nat} (ps : List Packet) (skip : ∀ p ∈ ps, p.req.target ≠ g)
    (ok : ps.foldlM (applyPacket w o) b = some t) : t g = b g := by
  induction ps generalizing b with
  | nil =>
    change some b = some t at ok
    cases Option.some.inj ok
    rfl
  | cons p tail ih =>
    cases h : applyPacket w o b p with
    | none => simp [List.foldlM,h] at ok
    | some mid =>
      rw [ih (b := mid) (fun q hq => skip q (by simp [hq])) (by simpa [List.foldlM,h] using ok)]
      exact unchanged h (Ne.symm (skip p (by simp)))

end Flat.Local.Handover
