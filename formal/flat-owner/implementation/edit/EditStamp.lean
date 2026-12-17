import FlatV.EditPermissionModel

/-! The model stamp of the row an edit writes, and the target row after the call. A new
registration's stamp binds the issuer's stamp, the context (domain, target, the group's head
after the write) and both facts; a one-time key has no possession fact. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {k : Credential}
  {g h : Local.Group} {x : Option Credential} {l : Ledger} {r : Agile.Row} {u v : Scheme}

def possessionFact (newKey : Credential) : Nat :=
  match scheme newKey.key with
  | .reusable id => factHash 2 id
  | .oneTime _ => 0

def nextStamp (s : Sevm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group)
    (x : Option Credential) : Ledger → Agile.Row → Local.Group → Nat :=
  fun _ r h =>
    if r = target s then
      match x with
      | none => 0
      | some newKey =>
        bindHash (c.stamp m.ledger (actor s) g)
          (contextHash (domainWord s (c.plan m.ledger.current.base.era)) (rowId (target s))
            (historyHead (target s).group h) h.epoch h.writes.length)
          (factHash 1 (Agile.ident (scheme k.key))) (possessionFact newKey)
    else c.stamp m.ledger r h

def nextCodec (s : Sevm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group)
    (x : Option Credential) : Codec :=
  { c with stamp := nextStamp s c m k g x }

theorem stamp_stable (ne : r ≠ target s) : nextStamp s c m k g x l r h = c.stamp m.ledger r h := by
  simp only [nextStamp, ite_eq_right ne]

theorem Alike.headOf_eq {a : Devm} (al : Alike a b) (own : (selfCode s b).toList ≠ []) (z : Nat) :
    headOf s a z = headOf s b z := by
  unfold headOf
  simp only [al.sto, al.material own]

/-- `_planHash` and the era are kept, and so is the owner's code: the plan word reads the same. -/
theorem planWord_keep {a : Devm} (own : (selfCode s b).toList ≠ [])
    (s0 : sto a s.currentTarget 0 = sto b s.currentTarget 0) (s1 : sto a s.currentTarget 1 = sto b s.currentTarget 1)
    (code : ∀ z, (b.getCode z).toList ≠ [] → a.getCode z = b.getCode z) :
    planWord s a = planWord s b := by
  have mat : genesisMaterial s a = genesisMaterial s b := by
    unfold genesisMaterial
    rw [show selfCode s a = selfCode s b from code _ own]
  unfold planWord
  rw [s0, s1, mat]

theorem possession_submitted (chain : Nat) :
    possessionFact (rowCredential chain (submitted s)) = acceptance s := by
  unfold possessionFact acceptance rowCredential submitted
  by_cases h : keyWord s 68 128 = 0
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]
    rfl

/-- The context `_install` binds is the model's context of the group after the write. -/
theorem context_eq {o c2 : Devm} (hash : c.slot = mapSlot) (genesis : GenesisOf s b c)
    (head : c.head = historyHead) (ht : cdw s 36 < 2^128) (al : Alike o b)
    (s0 : sto c2 s.currentTarget 0 = sto b s.currentTarget 0)
    (s1 : sto c2 s.currentTarget 1 = sto b s.currentTarget 1)
    (code2 : ∀ z, (b.getCode z).toList ≠ [] → c2.getCode z = b.getCode z)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (nz : keyWord s 68 0 ≠ 0) (bytes : keyBytes (replacement s d) = editKeyBytes s) :
    installContext s c2 (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) =
      contextHash (domainWord s (c.plan m.ledger.current.base.era)) (rowId (target s))
        (historyHead (target s).group (newPrefix s d m)) (newPrefix s d m).epoch
        (newPrefix s d m).writes.length := by
  have own := genesis_code genesis
  have ho := Alike.headOf_eq al own (cdw s 36)
  have th := target_head hash genesis head ht dst
  have pw := planWord_keep own s0 s1 code2
  have pl : planWord s b % 2^256 = c.plan m.ledger.current.base.era := (planWord_view genesis).trans src.plan
  have hsome : replacement s d = some (installed s d) := ite_eq_right nz
  have fb : keyBytes (some (installed s d)) = fieldBytes (keyWord s 68) := by
    rw [← hsome]
    exact bytes
  have hist : historyHead (target s).group (newPrefix s d m) =
      installHash (cdw s 36) (keyWord s 68) (headOf s b (cdw s 36)) := by
    rw [th, newPrefix, hsome, historyHead, Local.Group.put, historyDigest_install fb, head]
    rw [show rowId ⟨(target s).group, (target s).id⟩ = cdw s 36 from rowId_target s]
    rfl
  simp only [installContext, pw, pl, ho, rowId_target, hist]
  rw [th]
  simp only [newPrefix, Local.Group.put, List.length_cons]

/-- The stamp `_install` stores is the model's stamp of the new registration, over the group
after the write. -/
theorem stamp_bind (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) :
    nextStamp s c m k g (replacement s d) l (target s) (newPrefix s d m) = (lookup s d 36).stamp := by
  obtain ⟨hs, ht, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨o, c2, al, _, look, _, _, _, s0, s1, code2, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  obtain ⟨eq, _, _, _, _, bytes⟩ := edit_credential image fresh fork sel nz sep.apart run
  obtain ⟨_, view, st⟩ := signer_view hash genesis hs src row
  have idk : Agile.ident (scheme k.key) = (lookup s b 4).id := by
    rw [← view, rowCredential_ident]
  have hsome : replacement s d = some (installed s d) := ite_eq_right nz
  have cx := context_eq hash genesis head ht al s0 s1 code2 src dst nz bytes
  rw [look]
  simp only [nextStamp, ↓reduceIte, hsome, liveRow, installStamp, cx, idk, ← st, eq, possession_submitted]

/-- The target row after the call is the model's: absent after a deletion, the installed
credential with the model stamp after an installation. -/
theorem edit_target (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) :
    live c (words s d) (target s) =
      (replacement s d).map (fun x => (x, nextStamp s c m k g (replacement s d) l (target s) (newPrefix s d m))) := by
  obtain ⟨_, ht, _, _, _, _, _, code⟩ := edit_bounds image fresh fork sel run
  have gd := genesis.keep code
  have lv := live_view hash gd.key gd.stamp (rowId_target s) rfl ht
  rw [lv]
  show viewLive c.chain (lookup s d 36) = _
  by_cases zero : keyWord s 68 0 = 0
  · rw [replacement, ite_eq_left zero, Option.map_none, (edit_delete_blank image fresh fork sel zero run).1]
    rfl
  have hsome : replacement s d = some (installed s d) := ite_eq_right zero
  obtain ⟨_, c2, _, _, look, _⟩ := (edit_live image fresh fork sel zero sep run).1.live
  have era : (lookup s d 36).era ≠ 0 := by
    rw [look]
    exact eraWord_ne_zero _
  rw [stamp_bind image fresh fork sel zero sep run hash genesis head src dst row, hsome, Option.map_some, viewLive,
    ite_eq_right era, chain, ← installed_live image fresh fork sel zero sep run]

/-- The two events of an installation in model terms: the new stamp, the issuer's model stamp,
the model context of the group after the write, both facts and the new value's encoding. -/
theorem edit_install_model_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (sep : Separated s b) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) :
    d.logs = b.logs ++
      [installedLog s
        (Nat.toB256 (nextStamp s c m k g (replacement s d) l (target s) (newPrefix s d m)))
        (Nat.toB256 (c.stamp m.ledger (actor s) g))
        (Nat.toB256 (contextHash (domainWord s (c.plan m.ledger.current.base.era)) (rowId (target s))
          (historyHead (target s).group (newPrefix s d m)) (newPrefix s d m).epoch
          (newPrefix s d m).writes.length))
        (Nat.toB256 (factHash 1 (Agile.ident (scheme k.key)))) (Nat.toB256 (possessionFact (installed s d))),
      writtenLog s (Nat.toB256 (rowId (target s)))
        (Nat.toB256 (nextStamp s c m k g (replacement s d) l (target s) (newPrefix s d m)))
        (toU8 (keyBytes (replacement s d)))] := by
  obtain ⟨hs, ht, _⟩ := edit_bounds image fresh fork sel run
  obtain ⟨o, c2, al, logs, look, _, _, _, s0, s1, code2, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  obtain ⟨eq, _, _, _, _, bytes⟩ := edit_credential image fresh fork sel nz sep.apart run
  obtain ⟨_, view, st⟩ := signer_view hash genesis hs src row
  have idk : Agile.ident (scheme k.key) = (lookup s b 4).id := by
    rw [← view, rowCredential_ident]
  have cx := context_eq hash genesis head ht al s0 s1 code2 src dst nz bytes
  have bind := stamp_bind (l := l) image fresh fork sel nz sep run hash genesis head src dst row
  have stampEq : nextStamp s c m k g (replacement s d) l (target s) (newPrefix s d m) =
      installStamp s c2 (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
        (factHash 1 (lookup s b 4).id) (acceptance s) := by
    rw [bind, look]
    rfl
  have fact : possessionFact (installed s d) = acceptance s := by
    rw [eq, possession_submitted]
  rw [stampEq, ← cx, ← st, idk, fact, rowId_target, bytes, logs]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.stamp_bind
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_target
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_install_model_logs
