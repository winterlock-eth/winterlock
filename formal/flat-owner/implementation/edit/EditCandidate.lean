import FlatV.EditEnvironment
import FlatV.EditPermissionModel

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {v : Scheme} {k : Credential} {g : Local.Group}

def action (s : Sevm) (d : Devm) (m : Agile.State) (g : Local.Group) :=
  Agile.Action.edit m.ledger.current.base.era (packet s d m g)

/-- Profile and verifier interpretations for the two different signing
roles. A new tree requires an active profile but no proof of possession. -/
structure Checks (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (k : Credential) (g : Local.Group) : Prop where
  issuer : Interprets s b e (scheme k.key)
  grant : Agile.kind (scheme k.key) = false → SoundFor s b e k (modelDigest s c m g (replacement s d) 0)
    (.edit (domain s) m.ledger.current.base.era (changeRequest s d m g))
  proposed : keyWord s 68 0 ≠ 0 → Interprets s b e (scheme (installed s d).key)
  accept : keyWord s 68 0 ≠ 0 → Agile.kind (scheme (installed s d).key) = false →
    SoundFor s b e (installed s d) (modelDigest s c m g (replacement s d) 1)
      (.possession (domain s) m.ledger.current.base.era (changeRequest s d m g))

theorem issuer_found (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (pre : RepAt c (words s b) m (actor s) v) :
    ∃ k g, Agile.row m (actor s) = some (k,g) := by
  cases h : Agile.row m (actor s) with
  | some p => exact ⟨p.1,p.2,rfl⟩
  | none =>
    have empty := pre.credential
    rw [h,Option.map_none] at empty
    have read := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
    dsimp only at read
    rw [empty] at read
    have blanked : lookup s b 4 = blank := read
    have allow := edit_permission image fresh fork sel run
    simp only [Allowed,blanked] at allow
    split_ifs at allow
    · exact (allow.1 rfl).elim
    rcases allow with manage | issue
    · exact (manage rfl).elim
    exact ((by decide : blank.rights &&& 12 ≠ 12) issue.2.2.2.1).elim

theorem grant_checked (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (src : RepAt c (words s b) m (actor s) (scheme k.key))
    (old : Prior s b c m k g) (bytes : keyBytes (replacement s d) = editKeyBytes s)
    (reusable : Agile.kind (scheme k.key) = false) (checks : Checks s b d c m e k g) :
    Agile.checkKey e m.catalog k.key (.edit (domain s) m.ledger.current.base.era
      (changeRequest s d m g)) (bytesAt s 260) = true := by
  have height : keyHeight k.key = 0 := by
    cases key : k.key <;> simp [key,scheme,Agile.kind,keyHeight] at reusable ⊢
  have same : signing k = issuerKey s b := by
    simp only [signing,issuerKey,old.profile,old.material,old.reusable reusable,height]
  apply accepted_model hash src checks.issuer (checks.grant reusable) (old.digest_eq bytes 0)
  rw [same]
  exact (edit_grant image fresh fork sel run).2

theorem well_formed (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot)
    (dst : RepAt c (words s b) m (target s) v)
    (profile : keyWord s 68 0 ≠ 0 → RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (old : Prior s b c m k g) (bytes : keyBytes (replacement s d) = editKeyBytes s)
    (checks : Checks s b d c m e k g) :
    Agile.installable e m (changeRequest s d m g).op = true ∧
    Local.wellFormed ((Agile.rules e (domain s) m.catalog).ordinary m.ledger.current.base.era)
      (domain s).owner (packet s d m g) = true := by
  by_cases zero : keyWord s 68 0 = 0
  · simp only [Local.wellFormed,packet,changeRequest,replacement,ite_eq_left zero,Agile.installable]
    exact ⟨trivial,edit_delete_present image fresh fork sel zero run hash dst⟩
  obtain ⟨stored,valid,kind,manager⟩ := edit_credential image fresh fork sel apart zero run
  have active := installed_active image fresh fork sel apart zero run hash (profile zero) (checks.proposed zero)
  have globalScope : (!(installed s d).rights.manage || (installed s d).rights.scope == .all) = true := by
    by_cases h : (installed s d).rights.manage = true
    · have eq : (installed s d).rights.scope = .all := (manager h).1
      simp [eq]
    simp [h]
  refine ⟨?_,?_⟩
  · simp only [changeRequest,replacement,ite_eq_right zero,Agile.installable,active,globalScope,Bool.true_and]
  have next : replacement s d = some (installed s d) := ite_eq_right zero
  unfold Local.wellFormed
  simp only [packet,changeRequest,next,Bool.and_eq_true]
  refine ⟨valid,?_⟩
  cases key : (installed s d).key with
  | wots => rfl
  | reusable =>
    have reuse : Agile.kind (scheme (installed s d).key) = false := by rw [key]; rfl
    have noFlag : oneTimeByte s b (keyWord s 68 0) = 0 := by
      have value := kind.symm.trans reuse
      simpa using value
    have auth := (edit_proofs image fresh fork sel zero run).2.2
    rw [ite_eq_left noFlag,← installed_signing stored] at auth
    have verified := accepted_model hash (profile zero) (checks.proposed zero)
      (checks.accept zero reuse) (old.digest_eq bytes 1) auth
    rw [key,changeRequest,next] at verified
    exact verified

theorem candidate_eq (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (apart : Apart s)
    (run : Exec 0 s b (.ok d)) (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (src : RepAt c (words s b) m (actor s) (scheme k.key))
    (dst : RepAt c (words s b) m (target s) v)
    (profile : keyWord s 68 0 ≠ 0 → RepAt c (words s b) m (target s) (scheme (installed s d).key))
    (found : Agile.row m (actor s) = some (k,g)) (valid : k.valid = true)
    (stamps : ∀ a h, Agile.row m (target s) = some (a,h) → c.stamp m.ledger (target s) h ≠ 0)
    (unique : BlankUnique s) (old : Prior s b c m k g) (checks : Checks s b d c m e k g) :
    Agile.kind (scheme k.key) = false ∧
    Agile.candidate e (domain s) m (action s d m g) = some (updated s d m g) := by
  have allowed := edit_permission_model image fresh fork sel apart run hash chain src dst found stamps unique
  have kind := issuer_reusable valid allowed
  have bytes := key_bytes image fresh fork sel apart run unique
  have checked := grant_checked image fresh fork sel run hash src old bytes kind checks
  obtain ⟨ready,wf⟩ := well_formed image fresh fork sel apart run hash dst profile old bytes checks
  let w := Agile.rules e (domain s) m.catalog
  have issuer : Local.issuer m.ledger.current.base.book (packet s d m g).req = some (k,g) := found
  have ok : Local.ok (w.ordinary m.ledger.current.base.era) (domain s).owner
      m.ledger.current.base.book (packet s d m g) = true := by
    rw [Local.ok,issuer]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true rfl,decide_eq_true rfl⟩,allowed⟩,wf⟩,checked⟩
  refine ⟨kind,?_⟩
  have install : Agile.installable e m (packet s d m g).req.op = true := ready
  simp only [action,Agile.candidate,install,↓reduceIte,change,Recovery.edit,Reconcile.edit,Local.applyPacket]
  rw [ite_eq_left ok]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
