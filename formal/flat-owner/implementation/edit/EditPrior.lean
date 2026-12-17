import FlatV.EditBridge

/-! What the edit reads at entry, in model terms (`Prior`): the plan word, the issuer's row and the
target group's head. History and signature results take this bundle instead of the two `RepAt`s. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {v u : Scheme}
    {k : Credential} {g : Local.Group}

structure Prior (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) (k : Credential) (g : Local.Group) : Prop where
  plan : planWord s b % 2^256 = c.plan m.ledger.current.base.era
  live : (lookup s b 4).era ≠ 0
  key : rowCredential c.chain (lookup s b 4) = k
  stamp : (lookup s b 4).stamp = c.stamp m.ledger (actor s) g
  head : headOf s b (cdw s 36) = ⟨c.head (target s).group (m.ledger.current.base.book (target s).group),
    (m.ledger.current.base.book (target s).group).epoch,
    (m.ledger.current.base.book (target s).group).writes.length⟩

theorem prior (hash : c.slot = mapSlot) (genesis : GenesisOf s b c) (head : c.head = historyHead)
    (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128)
    (src : RepAt c (words s b) m (actor s) v) (dst : RepAt c (words s b) m (target s) u)
    (row : Agile.row m (actor s) = some (k,g)) : Prior s b c m k g := by
  obtain ⟨live, key, stamp⟩ := signer_view hash genesis hs src row
  exact ⟨(planWord_view genesis).trans src.plan, live, key, stamp, target_head hash genesis head ht dst⟩

/-- The digest the bytecode signs is the model's digest (`digest_law` over `Prior`). -/
theorem Prior.digest_eq {x : Option Credential} (h : Prior s b c m k g) (bytes : keyBytes x = editKeyBytes s)
    (role : Nat) {deadline : Nat} (dl : deadline < 2^64) :
    editHash s b role deadline = modelDigest s c m g x role deadline := by
  have st : (rowView s b (cdw s 4)).stamp % 2^256 = c.stamp m.ledger (actor s) g := by
    rw [Nat.mod_eq_of_lt (rowView_stamp_lt s b _)]
    exact h.stamp
  unfold editHash modelDigest modelBody editBody
  rw [h.plan, st, h.head]
  simp only [rowId_actor, rowId_target, bytes, Nat.mod_eq_of_lt dl]

/-- For an installation, the model's head of the group after the write is the head `_advance`
computes from the head read at entry. -/
theorem Prior.head_eq (h : Prior s b c m k g) (head : c.head = historyHead) (nz : keyWord s 68 0 ≠ 0)
    (bytes : keyBytes (replacement s d) = editKeyBytes s) :
    historyHead (target s).group (newPrefix s d m) =
      installHash (cdw s 36) (keyWord s 68) (headOf s b (cdw s 36)) := by
  have hsome : replacement s d = some (installed s d) := ite_eq_right nz
  have fb : keyBytes (some (installed s d)) = fieldBytes (keyWord s 68) := by
    rw [← hsome]
    exact bytes
  rw [h.head, newPrefix, hsome, historyHead, Local.Group.put, historyDigest_install fb, head]
  rw [show rowId ⟨(target s).group, (target s).id⟩ = cdw s 36 from rowId_target s]
  rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.prior
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Prior.digest_eq
#print axioms Blanc.Lift.FlatSafeOwner.Edit.Prior.head_eq
