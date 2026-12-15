import FlatV.EditWire

/-! Replay a group in chronological order. Group.writes is newest first.
All bytes below depend only on the model inputs and the member domain. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {v u : Scheme}
    {k : Credential} {g : Local.Group}

def historyDigest (group epoch : Nat) : List (Nat × Option Credential) → Nat
  | [] => 0
  | (i,x) :: earlier =>
    Hk (be 32 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff ++
      be 32 (historyDigest group epoch earlier) ++ be 32 epoch ++ be 32 earlier.length ++
      be 32 (rowId ⟨group,i⟩) ++ keyBytes x)

def historyHead (group : Nat) (h : Local.Group) := historyDigest group h.epoch h.writes

def modelDigest (s : Sevm) (c : Codec) (m : Agile.State) (g : Local.Group)
    (x : Option Credential) (role : Nat) :=
  let old := m.ledger.current.base.book (target s).group
  let body := Hk (be 32 (rowId (target s)) ++ be 32 (historyHead (target s).group old) ++
    be 32 old.epoch ++ be 32 old.writes.length ++ keyBytes x)
  statementWord (domainWord s (c.plan m.ledger.current.base.era)) (role+1) (rowId (actor s))
    (c.stamp m.ledger (actor s) g) body

structure Prior (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group) : Prop where
  plan : words s b 1 = c.plan m.ledger.current.base.era
  stamp : (lookup s b 4).stamp = c.stamp m.ledger (actor s) g
  profile : (lookup s b 4).id = Agile.ident (scheme k.key)
  material : (lookup s b 4).material = keyMaterial k.key
  reusable : Agile.kind (scheme k.key) = false → (lookup s b 4).height = 0
  digest : words s b (editHeadSlot s (words s b)) =
    historyHead (target s).group (m.ledger.current.base.book (target s).group)
  epoch : oldEpoch s (words s b) = (m.ledger.current.base.book (target s).group).epoch
  count : words s b (editHeadSlot s (words s b)+1) / 2^64 % 2^64 =
    (m.ledger.current.base.book (target s).group).writes.length

theorem prior (hash : c.slot = mapSlot) (head : c.head = historyHead)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (found : Agile.row m (actor s) = some (k,g)) : Prior s b c m k g := by
  have liveKey := src.credential
  rw [found,Option.map_some] at liveKey
  have fields := row_corresponds (s := s) (b := b) hash (rowId_actor s) rfl
  dsimp only at fields
  rw [liveKey] at fields
  obtain ⟨id,_,stamp,material,reusable⟩ := fields
  have plan := src.plan
  have dig := dst.digest
  have ep := dst.groupEpoch
  have count := dst.writes
  simp only [planHash,Field.read,Nat.div_one,Nat.reduceMul,Nat.reducePow] at plan
  erw [Nat.mod_eq_of_lt (sto_lt ..)] at plan
  refine ⟨plan,stamp,id,material,reusable,?_,?_,?_⟩
  all_goals
    simp only [oldEpoch,editHeadSlot,target,headSlot,groupWords,hash,head,groups,era,
      headDigest,headEpoch,headWrites,Field.read,atOffset,Nat.add_zero,
      Nat.reduceMul,Nat.reducePow,Nat.div_one] at dig ep count ⊢
  · erw [Nat.mod_eq_of_lt (sto_lt ..)] at dig
    exact dig
  · exact ep
  · exact count

theorem Prior.digest_eq (h : Prior s b c m k g)
    (bytes : keyBytes (replacement s d) = editKeyBytes s) (role : Nat) :
    modelDigest s c m g (replacement s d) role = editHash s (words s b) role := by
  simp only [modelDigest,rowId_target,rowId_actor,← h.plan,← h.stamp,← h.digest,← h.epoch,← h.count,bytes]
  rfl

theorem Prior.head_eq (h : Prior s b c m k g) (head : c.head = historyHead)
    (bytes : keyBytes (replacement s d) = editKeyBytes s) :
    c.head (target s).group (Local.result (changeRequest s d m g).op) = writeHash s (words s b) := by
  rw [head]
  simp only [changeRequest,Local.result,Local.Group.put,historyHead,historyDigest,bytes]
  have old := h.digest
  unfold historyHead at old
  rw [← old,← h.epoch,← h.count]
  have id : rowId ⟨(target s).group,(target s).id⟩ = cdw s 36 := rowId_target s
  rw [id]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
