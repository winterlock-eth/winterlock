import FlatV.EditFrame

/-! The model's candidate for the edit call is the updated state: the issuer is found, the grant
and (for a new reusable key) the possession proof check through the deadline oracle, the new key
is active, and the request is permitted and well formed. The survivor reads as a manager after
all writes. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {s : Sevm} {b d o : Devm} {c : Codec} {m : Agile.State} {e : Deadline.Env}
  {u v : Scheme} {k : Credential} {g : Local.Group} {reads : Agile.Row → Scheme → Prop}

/-- The packet the model's edit call carries: the request, the grant's proof and the possession
proof. -/
def packet (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) : Local.Packet :=
  ⟨changeRequest s d m g, (grantBytes s).map UInt8.toNat, bytesAt s 292⟩

theorem plain_action (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) :
    Deadline.plain (action s d m g) = .edit m.ledger.current.base.era (packet s d m g) := rfl

theorem keyAt_id {mem : Mem} {K : Nat} (key : KeyAt s mem K 68) : keyId mem K = keyWord s 68 0 := by
  have lt : keyWord s 68 0 < 2^256 := cdw_lt s _
  unfold keyId
  rw [key.id, toNat_toB256', Nat.mod_eq_of_lt lt]

/-- The state at which the submitted profile was checked: the possession verifier's state for a
new reusable key, `_valid`'s state for a new one-time key, any state alike the entry state for a
deletion. The profile's gate and observation hold there. -/
structure Checked (s : Sevm) (b o : Devm) : Prop where
  alike : Alike o b
  gate : keyWord s 68 0 ≠ 0 → Gate s o (keyWord s 68 0)
  observed : keyWord s 68 0 ≠ 0 →
    ObservedMatches o (keyWord s 68 0) (profileWord (sto o s.currentTarget) (keyWord s 68 0))
  possession : keyWord s 68 0 ≠ 0 → keyWord s 68 128 = 0 → ∃ mem K, KeyAt s mem K 68 ∧
    VerifiedAt s o mem K (editHash s o 1 (grantDeadline s)) 0 (slicePtr s 292) (sliceLen s 292)

theorem edit_checked (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ o, Checked s b o := by
  by_cases zero : keyWord s 68 0 = 0
  · exact ⟨b, Alike.refl b, fun nz => (nz zero).elim, fun nz => (nz zero).elim, fun nz => (nz zero).elim⟩
  obtain ⟨_, r⟩ := edit_path image fresh fork sel zero run
  by_cases flat : keyWord s 68 128 = 0
  · have pos := r.possession
    rw [ite_eq_left flat] at pos
    obtain ⟨⟨row, mem, K, al, _, key, ⟨v⟩⟩, _⟩ := pos
    have hid := keyAt_id key
    refine ⟨row, al, fun _ => ?_, fun _ => ?_, fun _ _ => ⟨mem, K, key, ⟨v⟩⟩⟩
    · rw [← hid]
      exact v.gate
    · rw [← hid]
      exact v.observed_at fork
  · obtain ⟨checked, al, valid⟩ := r.valid
    obtain ⟨ab, db⟩ := profileWord_bounds (sto checked s.currentTarget) (keyWord s 68 0)
    exact ⟨checked, al, fun _ => valid.active.1, fun _ => presentFor_observed ab db valid.active.2,
      fun _ h => (flat h).elim⟩

/-- The issuer's row is present: a blank row has neither the manager bit nor the issuing bits. -/
theorem issuer_found (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (pre : RepAt c (words s b) m (actor s) v) :
    ∃ k g, Agile.row m (actor s) = some (k,g) := by
  cases h : Agile.row m (actor s) with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    have hs := (edit_bounds image fresh fork sel run).1
    have allow := edit_permission image fresh fork sel run
    unfold Allowed at allow
    dsimp only at allow
    have rights : (lookup s b 4).rights = 0 := by
      have corr := row_corresponds (s := s) (b := b) hash genesis.key genesis.stamp (rowId_actor s) rfl hs
      simp only [pre.credential, h, Option.map_none] at corr
      rw [show lookup s b 4 = rowView s b (cdw s 4) from rfl, corr]
      rfl
    by_cases self : cdw s 4 = cdw s 36
    · rw [ite_eq_left self, rights] at allow
      exact absurd allow.1 (by decide)
    · rw [ite_eq_right self, rights] at allow
      rcases allow with manage | ⟨_, _, _, bits, _⟩
      · exact absurd manage (by decide)
      · exact absurd bits (by decide)

/-- Only the target can acquire a manager from the new credential. -/
theorem updated_canonical (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (old : ∀ r, Canonical m r) :
    ∀ r, Canonical (updated s d m g) r := by
  intro r a h found
  by_cases same : r = target s
  · rw [same, updated_target] at found
    by_cases zero : keyWord s 68 0 = 0
    · simp [replacement, zero] at found
    simp only [replacement, ite_eq_right zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
    rw [← found.1]
    exact (edit_credential image fresh fork sel zero sep.apart run).2.2.2.1
  rw [updated_other same] at found
  exact old r a h found

/-- The survivor can be the new manager itself. Its row and profile are both read from the
storage inspected after all writes. -/
theorem survivor_manager {C : Codec} {E : Agile.Env} (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (hash : C.slot = mapSlot) (genesis : GenesisOf s b C)
    (rep : Rep C reads (words s d) (updated s d m g))
    (cover : ∀ a h, Agile.row (updated s d m g) (survivor s) = some (a,h) → reads (survivor s) (scheme a.key))
    (hint : ∃ v, reads (survivor s) v)
    (history : ∃ plan, Agile.Run (domain s) (Agile.initial plan) m)
    (env : ∀ i : Inspection s d (survivor s), ProfileEnvironment C E i) :
    Agile.manager E (updated s d m g) (survivor s) = true := by
  obtain ⟨_, _, hsur, _, _, _, _, code⟩ := edit_bounds image fresh fork sel run
  have surv := edit_survivor image fresh fork sel run
  obtain ⟨i⟩ := inspect (s := s) (b := d) (r := survivor s)
    (by rw [rowId_survivor]; omega) (by rw [rowId_survivor]; exact surv)
  have law := read_law fork hash (by rw [rowId_survivor]; exact hsur)
    (by rw [rowId_survivor]; rfl) (genesis.keep code) (profile_law fork hash (env i))
  obtain ⟨a, _, facts⟩ := manager_facts i law
  obtain ⟨v, read⟩ := hint
  obtain ⟨h, row, _⟩ := live_registration (rep _ v read) facts.found
  have post := rep _ _ (cover a h row)
  have enabled := post.catalog.symm.trans facts.enabled
  obtain ⟨_, prior⟩ := history
  exact manager_of_row (updated_canonical image fresh fork sel sep run (canonical_reachable prior) _)
    row facts.right enabled (facts.present (post.kindOf enabled))

/-- The new key is active where the model installs it, and a manager is unscoped. -/
theorem new_installable (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (checked : Checked s b o)
    (proposed : keyWord s 68 0 ≠ 0 → RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (env : keyWord s 68 0 ≠ 0 → NewEnvironment s o c e.votes) (a : Deadline.Action) :
    Agile.installable (e.signing a) m (changeRequest s d m g).op = true := by
  by_cases zero : keyWord s 68 0 = 0
  · simp only [changeRequest, replacement, ite_eq_left zero, Agile.installable]
  obtain ⟨eq, _, _, manager, _⟩ := edit_credential image fresh fork sel zero sep.apart run
  have named : Agile.ident (scheme (installed s d).key) = keyWord s 68 0 := by
    rw [eq, rowCredential_ident]
    rfl
  have obs := checked.observed zero
  rw [profileWord_eq hash] at obs
  have active := new_active hash checked.alike (checked.gate zero) obs named (proposed zero) (env zero) a
  have globalScope : (!(installed s d).rights.manage || (installed s d).rights.scope == .all) = true := by
    by_cases h : (installed s d).rights.manage = true
    · have scope : (installed s d).rights.scope = .all := (manager h).1
      simp [scope]
    simp [h]
  simp only [changeRequest, replacement, ite_eq_right zero, Agile.installable, active, globalScope, Bool.true_and]

/-- The request is well formed: a deletion names a present row, a new key is valid, and a new
reusable key's possession proof checks. -/
theorem well_formed (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (head : c.head = historyHead) (checked : Checked s b o)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g))
    (proposed : keyWord s 68 0 ≠ 0 → RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (env : keyWord s 68 0 ≠ 0 → NewEnvironment s o c e.votes)
    (sound : keyWord s 68 0 ≠ 0 → Agile.kind (scheme (installed s d).key) = false →
      PossessionSound s o d c m e g) :
    Local.wellFormed ((Agile.rules (e.signing (action s d m g)) (domain s) m.catalog).ordinary
      m.ledger.current.base.era) (domain s).owner (packet s d m g) = true := by
  by_cases zero : keyWord s 68 0 = 0
  · simp only [Local.wellFormed, packet, changeRequest, replacement, ite_eq_left zero]
    exact edit_delete_present image fresh fork sel zero run hash genesis dst
  obtain ⟨hs, ht, _, _, _, _, pspan, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨eq, valid, kind, _, _, bytes⟩ := edit_credential image fresh fork sel zero sep.apart run
  have dl := (edit_grant image fresh fork sel run).2.2.1
  have next : replacement s d = some (installed s d) := ite_eq_right zero
  unfold Local.wellFormed
  simp only [packet, changeRequest, next, Bool.and_eq_true]
  refine ⟨valid, ?_⟩
  cases key : (installed s d).key with
  | wots => rfl
  | reusable =>
    have reuse : Agile.kind (scheme (installed s d).key) = false := by rw [key]; rfl
    have height : keyWord s 68 128 = 0 := by
      by_contra h
      have k2 : (installed s d).key = .wots (keyWord s 68 0) (keyWord s 68 32) (keyWord s 68 96)
          (keyWord s 68 128) := by
        rw [eq]
        simp only [rowCredential, submitted, h, ↓reduceIte]
      rw [k2] at key
      cases key
    have named : Agile.ident (scheme (installed s d).key) = keyWord s 68 0 := by
      rw [eq, rowCredential_ident]
      rfl
    obtain ⟨mem, K, kat, ⟨w⟩⟩ := checked.possession zero height
    have digest := digest_law hash genesis head hs ht src dst row bytes 1 dl
    have ok := possessed fork hash genesis checked.alike kat w pspan digest named height (proposed zero)
      (env zero) (sound zero reuse)
    simp only [changeRequest, next] at ok
    rw [key] at ok
    exact ok

/-- The model's candidate for the call is the updated state. -/
theorem candidate_eq (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) (data : s.data.length < 2^256)
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (head : c.head = historyHead) (checked : Checked s b o)
    (src : RepAt c (words s b) m (actor s) (scheme k.key)) (dst : RepAt c (words s b) m (target s) u)
    (proposed : keyWord s 68 0 ≠ 0 → RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (row : Agile.row m (actor s) = some (k,g)) (valid : k.valid = true)
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (unique : BlankUnique s)
    (grantEnv : GrantEnvironment s b c e.votes)
    (grant : Agile.kind (scheme k.key) = false → GrantSound s b d c m e k g)
    (env : keyWord s 68 0 ≠ 0 → NewEnvironment s o c e.votes)
    (sound : keyWord s 68 0 ≠ 0 → Agile.kind (scheme (installed s d).key) = false →
      PossessionSound s o d c m e g) :
    Agile.kind (scheme k.key) = false ∧
    Agile.candidate (e.signing (action s d m g)) (domain s) m (Deadline.plain (action s d m g)) =
      some (updated s d m g) := by
  obtain ⟨hs, ht, _, _, _, gspan, _, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨_, _, dl, answer⟩ := edit_grant image fresh fork sel run
  have allowed := edit_permission_model image fresh fork sel sep run hash chain genesis src dst row stamps unique
  have kind := issuer_reusable valid allowed
  have bytes := key_bytes image fresh fork sel sep.apart unique run
  have digest := digest_law hash genesis head hs ht src dst row bytes 0 dl
  have checkedGrant := granted fork answer hash genesis hs src row kind (gspan data) digest grantEnv (grant kind)
  have wf := well_formed image fresh fork sel sep run hash genesis head checked src dst row proposed env sound
  have ready : Agile.installable (e.signing (action s d m g)) m (packet s d m g).req.op = true :=
    new_installable (g := g) image fresh fork sel sep run hash checked proposed env (action s d m g)
  let w := Agile.rules (e.signing (action s d m g)) (domain s) m.catalog
  have issuer : Local.issuer m.ledger.current.base.book (packet s d m g).req = some (k,g) := row
  have ok : Local.ok (w.ordinary m.ledger.current.base.era) (domain s).owner m.ledger.current.base.book
      (packet s d m g) = true := by
    rw [Local.ok, issuer]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl, decide_eq_true rfl⟩, allowed⟩, wf⟩, checkedGrant⟩
  refine ⟨kind, ?_⟩
  rw [plain_action, Agile.candidate, ite_eq_left ready]
  simp only [change, Recovery.edit, Reconcile.edit, eq_self, ↓reduceIte, Local.applyPacket]
  rw [ite_eq_left ok]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_checked
#print axioms Blanc.Lift.FlatSafeOwner.Edit.issuer_found
#print axioms Blanc.Lift.FlatSafeOwner.Edit.survivor_manager
#print axioms Blanc.Lift.FlatSafeOwner.Edit.candidate_eq
