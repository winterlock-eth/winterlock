import FlatV.RetireRows

/-! Conditional refinement for a set of storage lookups. The signature
verdict and the interpretation of both manager checks remain separate
obligations. No post-state representation or storage update is assumed. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 600000

open Flat Flat.Storage Flat.Policy
variable {s : Sevm} {b d : Devm} {r : Agile.Row} {c : Codec} {v : Scheme}
  {m : Agile.State} {e : Agile.Env} {registration : Local.Group}

def actor (s : Sevm) : Agile.Row := ⟨cdw s 4 / 2^64,cdw s 4 % 2^64⟩
def witness (s : Sevm) : Agile.Row := ⟨cdw s 100 / 2^64,cdw s 100 % 2^64⟩
def domain (s : Sevm) : Agile.Domain := ⟨ownerOf s,chainOf s⟩

def request (s : Sevm) (m : Agile.State) (stamp : Local.Group) : Local.Request :=
  ⟨(actor s).group, (actor s).id, stamp, cdw s 36,
    .retire (m.ledger.current.base.book (cdw s 36)).epoch⟩

def retiredState (s : Sevm) (m : Agile.State) (stamp : Local.Group) : Agile.State :=
  let req := request s m stamp
  let base := m.ledger.current.base
  ⟨⟨⟨⟨base.era, Local.commit base.book req⟩, m.ledger.current.pending⟩,
    revised m.ledger req⟩,m.catalog⟩

/-- These are precisely the manager and verifier obligations used here.
The separate issuer group check follows from the compiled code. -/
structure Authorized (s : Sevm) (m : Agile.State) (e : Agile.Env) (k : Credential)
    (stamp : Local.Group) (sig : Sig) : Prop where
  issuer : Agile.row m (actor s) = some (k,stamp)
  manager : Agile.manager e m (actor s) = true
  verified : e.verify k.key (.edit (domain s) m.ledger.current.base.era (request s m stamp)) sig = true
  unaffected : (witness s).group ≠ cdw s 36
  survivor : Agile.manager e m (witness s) = true

theorem model_step {k : Credential} {sig : Sig} (call : Retired s b d)
    (a : Authorized s m e k registration sig) :
    Agile.step e (domain s) m (.edit m.ledger.current.base.era ⟨request s m registration,sig,[]⟩)
      (witness s) = some (retiredState s m registration) := by
  let req := request s m registration
  let w := Agile.rules e (domain s) m.catalog
  have issuer : Local.issuer m.ledger.current.base.book req = some (k,registration) := a.issuer
  have mgr := a.manager
  rw [Agile.manager,a.issuer] at mgr
  simp only [Option.any_some,Bool.and_eq_true] at mgr
  have allowed : Local.permission k req = true := by
    have sep : req.source ≠ req.target := call.separate
    rw [Local.permission,ite_eq_left sep]
    exact mgr.1.1.1
  have checked : (w.ordinary m.ledger.current.base.era).authorize k.key (domain s).owner req sig = true :=
    Bool.and_eq_true_iff.mpr ⟨mgr.2,a.verified⟩
  have can : Local.ok (w.ordinary m.ledger.current.base.era) (domain s).owner
      m.ledger.current.base.book ⟨req,sig,[]⟩ = true := by
    simp only [Local.ok,issuer,allowed,checked,Bool.and_true]
    simp [req,request,Local.expectedState,Local.wellFormed]
  have next : Agile.candidate e (domain s) m
      (.edit m.ledger.current.base.era ⟨req,sig,[]⟩) = some (retiredState s m registration) := by
    have ready : Agile.installable e m req.op = true := rfl
    simp only [Agile.candidate, ready, ↓reduceIte, change, Recovery.edit, Reconcile.edit, Local.applyPacket]
    rw [ite_eq_left can]
    rfl
  have retained : Agile.manager e (retiredState s m registration) (witness s) = true := by
    simpa only [Agile.manager,Agile.row,retiredState,Local.commit,request,ite_eq_right a.unaffected] using a.survivor
  rw [Agile.step,next]
  simp [Option.filter,retained]

/-- Per-lookup assumptions. The two head words must miss the fixed slots,
the queried row, its other group (if any), and the observed profile fields.
An empty group has digest zero. A different group's stamp depends only on
the history used at registration, even when its issuer has since retired. -/
structure Lookup (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State)
    (registration : Local.Group) (r : Agile.Row) (v : Scheme) : Prop where
  hash : c.slot = mapSlot
  eraSlot : Apart (slotOf s b) 0
  planSlot : Apart (slotOf s b) 1
  row : ∀ i, i < 5 → Apart (slotOf s b) (mapSlot (rowId r) 3 + i)
  rest : r.group ≠ cdw s 36 → ∀ i, i < 2 →
    Apart (slotOf s b) (headSlot (eraOf (words s b)) r.group + i)
  status : Apart (slotOf s b) (c.slot (Agile.ident v) 5)
  profileFlag : Apart (slotOf s b) (c.slot (Agile.ident v) 4 + 5)
  hist : r.group = cdw s 36 → (rowTag c (words s b) r).1 = eraOf (words s b) →
    (rowTag c (words s b) r).2 ≤ headEpoch.read (groupWords c (words s b) r.group)
  empty : r.group = cdw s 36 →
    c.head r.group ⟨(m.ledger.current.base.book r.group).epoch + 1, []⟩ = 0
  stable : r.group ≠ cdw s 36 → ∀ key stamp, Agile.row m r = some (key,stamp) →
    c.stamp (retiredState s m registration).ledger r stamp = c.stamp m.ledger r stamp

/-- `_head` shows the stored head once the epoch is past 0. -/
theorem headAt_stored (t : Nat → Nat) (g : Nat) (h : headEpoch.read (groupWords c t g) ≠ 0) :
    headAt c t g = ⟨headDigest.read (groupWords c t g), headEpoch.read (groupWords c t g),
      headWrites.read (groupWords c t g)⟩ := by
  unfold headAt
  dsimp only
  rw [ite_eq_right (fun hc => h hc.2.2.2.1)]

theorem preserve_lookup (call : Retired s b d) (pre : RepAt c (words s b) m r v)
    (a : Lookup s b c m registration r v) :
    RepAt c (words s d) (retiredState s m registration) r v := by
  have gen := call.era_eq a.eraSlot
  have z := call.slot0 a.eraSlot
  have keep : ∀ i, Apart (slotOf s b) i → words s d i = words s b i :=
    fun i h => call.writes.other i h.1 h.2
  have plan : planOf c (words s d) = c.plan m.ledger.current.base.era := by
    rw [←pre.plan]
    unfold planOf
    rw [show era.read (words s d) = era.read (words s b) by simp only [Field.read, era, z],
      show planHash.read (words s d) = planHash.read (words s b) by
        simp only [Field.read, planHash, keep 1 a.planSlot]]
  have word : ∀ f : Field, f.slot = 0 →
      f.read (statusWords c (words s d) (Agile.ident v)) = f.read (statusWords c (words s b) (Agile.ident v)) := by
    intro f h
    simp only [Field.read, statusWords, h, atOffset, a.hash, status, Nat.add_zero]
    rw [keep _ (by simpa only [a.hash] using a.status)]
  have catalog : phase c (words s d) (Agile.ident v) = m.catalog v := by
    rw [←pre.catalog]
    unfold phase
    dsimp only
    rw [word statusRetired rfl, word statusAdmitted rfl, gen]
  have kind : m.catalog v = .enabled → (profileOf c (words s d) (Agile.ident v)).oneTime = Agile.kind v := by
    intro enabled
    rw [←pre.kindOf enabled]
    unfold profileOf
    by_cases bi : builtinCode (Agile.ident v) ≠ 0
    · rw [ite_eq_left bi, ite_eq_left bi]
    rw [ite_eq_right bi, ite_eq_right bi]
    unfold tableProfile
    dsimp only
    rw [show oneTime.read (atSlot (words s d) (c.slot (Agile.ident v) profiles.slot)) =
        oneTime.read (atSlot (words s b) (c.slot (Agile.ident v) profiles.slot)) by
      simp only [Field.read, oneTime, profiles, atOffset]
      rw [keep _ a.profileFlag]]
  by_cases target : r.group = cdw s 36
  · have result := retire_group call a.hash target a.eraSlot (a.row 3 (by decide)) (a.hist target)
    have eq : (retiredState s m registration).ledger.current.base.book r.group =
        Local.result (.retire (m.ledger.current.base.book r.group).epoch) := by
      simp only [retiredState, Local.commit, request, target, ↓reduceIte]
    have past : headEpoch.read (groupWords c (words s d) r.group) ≠ 0 := by
      rw [result.1]
      simp [Local.result]
    refine ⟨gen.trans pre.generation,plan,?_,?_,?_,?_,catalog,kind⟩
    · rw [eq]
      exact result.1.trans (congrArg Nat.succ pre.groupEpoch)
    · rw [eq, headAt_stored _ _ past]
      exact result.2.1
    · rw [eq, headAt_stored _ _ past]
      exact result.2.2.1.trans (a.empty target).symm
    · rw [Agile.row,eq]
      exact result.2.2.2.1
  have eq : (retiredState s m registration).ledger.current.base.book r.group =
      m.ledger.current.base.book r.group := by
    simp only [retiredState, Local.commit, request, ite_eq_right target]
  have same : ∀ i, i < 2 → groupWords c (words s d) r.group i = groupWords c (words s b) r.group i := by
    intro i hi
    simp only [groupWords,gen,a.hash,groups,atOffset]
    exact keep _ (a.rest target i hi)
  have hd : headDigest.read (groupWords c (words s d) r.group) =
      headDigest.read (groupWords c (words s b) r.group) := by
    simp only [headDigest,Field.read,same 0 (by decide)]
  have he : headEpoch.read (groupWords c (words s d) r.group) =
      headEpoch.read (groupWords c (words s b) r.group) := by
    simp only [headEpoch,Field.read,same 1 (by decide)]
  have hw : headWrites.read (groupWords c (words s d) r.group) =
      headWrites.read (groupWords c (words s b) r.group) := by
    simp only [headWrites,Field.read,same 1 (by decide)]
  have hc : created.read (words s d) = created.read (words s b) := by
    simp only [created,Field.read,z]
  have hat : headAt c (words s d) r.group = headAt c (words s b) r.group := by
    unfold headAt
    dsimp only
    rw [hd, he, hw, hc, gen]
  refine ⟨gen.trans pre.generation,plan,?head,?writes,?digest,?credential,catalog,kind⟩
  case head =>
    rw [eq,←pre.groupEpoch,he]
  case writes =>
    rw [eq,←pre.writes,hat]
  case digest =>
    rw [eq,←pre.digest,hat]
  case credential =>
    have row : Agile.row (retiredState s m registration) r = Agile.row m r := by
      simp only [Agile.row,eq]
    rw [other_group call a.hash a.eraSlot a.row (a.rest target 1 (by decide)),pre.credential,row]
    cases old : Agile.row m r with
    | none => rfl
    | some pair =>
      obtain ⟨k,g⟩ := pair
      simp only [Option.map_some, a.stable target k g old]

/-- The nonempty lookup set must include the issuer and the survivor.
The manager and verifier premises refer to the pre-state only. -/
theorem Retired.step {k : Credential} {sig : Sig} {reads : Agile.Row → Scheme → Prop}
    (call : Retired s b d)
    (auth : Authorized s m e k registration sig)
    (pre : Rep c reads (words s b) m)
    (source : reads (actor s) (scheme k.key))
    (survivor : ∀ key stamp, Agile.row m (witness s) = some (key,stamp) →
      reads (witness s) (scheme key.key))
    (layout : ∀ i q, reads i q → Lookup s b c m registration i q) :
    ∃ t, Agile.step e (domain s) m (.edit m.ledger.current.base.era ⟨request s m registration,sig,[]⟩)
          (witness s) = some t ∧
        Rep c reads (words s d) t ∧
        Agile.manager e t (witness s) = true ∧
        live c (words s d) (actor s) = live c (words s b) (actor s) ∧
        (live c (words s d) (witness s)).isSome = true := by
  have step := model_step call auth
  have rep : Rep c reads (words s d) (retiredState s m registration) :=
    fun i q h => preserve_lookup call (pre i q h) (layout i q h)
  refine ⟨_,step,rep,(Agile.applied step).2,?_,?_⟩
  · have a := layout _ _ source
    exact other_group call a.hash a.eraSlot a.row (a.rest call.separate 1 (by decide))
  · obtain ⟨key,stamp,hr,_⟩ := Agile.manager_live auth.survivor
    have read := survivor _ _ hr
    have a := layout _ _ read
    rw [other_group call a.hash a.eraSlot a.row (a.rest auth.unaffected 1 (by decide)),
      (pre _ _ read).credential,hr]
    rfl

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.model_step
#print axioms Blanc.Lift.FlatSafeOwner.preserve_lookup
#print axioms Blanc.Lift.FlatSafeOwner.Retired.step
