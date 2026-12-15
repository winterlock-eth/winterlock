import FlatV.EditHistory

/-! A model stamp for the row installed by an edit. Self-rotation uses the
issuer's prior stamp. A one-time key has no possession proof. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {k : Credential}
  {g h : Local.Group} {x : Option Credential} {l : Ledger} {r : Agile.Row}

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
        let domain := domainWord s (c.plan m.ledger.current.base.era)
        let context := contextHash domain (rowId (target s)) (historyHead (target s).group h)
          h.epoch h.writes.length
        bindHash (c.stamp m.ledger (actor s) g) context (factHash 1 (Agile.ident (scheme k.key)))
          (possessionFact newKey)
    else c.stamp m.ledger r h

theorem stamp_stable (ne : r ≠ target s) :
    nextStamp s c m k g x l r h = c.stamp m.ledger r h := by
  simp only [nextStamp,ite_eq_right ne]

private theorem possession_eq (stored : Stored s d (mapSlot (cdw s 36) 3) 68) :
    possessionFact (installed s d) = acceptance s := by
  simp only [possessionFact,installed,credential,stored.depth,stored.id,acceptance]
  split_ifs <;> rfl

theorem stamp_bind (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (run : Exec 0 s b (.ok d)) (prior : Prior s b c m k g) (head : c.head = historyHead)
    (bytes : keyBytes (replacement s d) = editKeyBytes s) (nz : keyWord s 68 0 ≠ 0) :
    nextStamp s c m k g (replacement s d) (updated s d m g).ledger (target s)
      (Local.result (changeRequest s d m g).op) = registration s (words s b) (words s b 1) := by
  obtain ⟨_,_,_,_,_,applied⟩ := edit_path image fresh fork sel nz run
  have digest := prior.head_eq head bytes
  rw [head] at digest
  have someKey : replacement s d = some (installed s d) := ite_eq_right nz
  have epoch : (Local.result (changeRequest s d m g).op).epoch = oldEpoch s (words s b) :=
    prior.epoch.symm
  have count : (Local.result (changeRequest s d m g).op).writes.length = newCount s (words s b) :=
    congrArg Nat.succ prior.count.symm
  simp only [nextStamp,↓reduceIte,someKey,possession_eq applied.stored,rowId_target,
    digest,epoch,count,←prior.plan,←prior.stamp,←prior.profile]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
