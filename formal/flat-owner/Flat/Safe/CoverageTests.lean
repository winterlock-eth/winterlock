import Flat.Safe.Coverage
import Flat.Restore

/-! Symbolic transcripts for a single leaf. The RPC's execution history
and the relayer's stored queue are distinct from their request traffic. -/
namespace Flat.Safe.CoverageTests

open Flat.Safe.Coverage Device.OneTime
open Flat.Restore (pay snapshot)

def first : Event := ⟨10, 0, 123⟩
def second : Event := ⟨10, 0, 456⟩
def logged (e : Event) : Log := ⟨10, 4, [(e.index,e.digest)]⟩
def emptyView : View := ⟨10, [], [], []⟩

/-- Both clients can pass the actual decision, write, read and recheck
from the same snapshot. Neither has observed a prior release. -/
theorem both :
    pay snapshot first.digest = some (logged first, first.index) ∧
    pay snapshot second.digest = some (logged second, second.index) ∧
    Allowed (logged first) emptyView first ∧ Allowed (logged second) emptyView second := by
  refine ⟨by decide, by decide, ⟨by decide, ?_, by decide⟩, ⟨by decide, ?_, by decide⟩⟩ <;>
    intro a ha <;> simp [Seen,emptyView] at ha

theorem conflict : ¬OnePer [second,first] := by
  intro good
  have bad := good second (by simp) first (by simp) rfl
  exact (by decide : second.digest ≠ first.digest) bad

/-- Both network sources report all stored data truthfully. The first
request reached validation but neither queue nor execution history.
It can precede the second read and still be absent from that read. -/
theorem validation_only :
    Allowed (logged first) emptyView first ∧
    Allowed (logged second) emptyView second ∧
    ¬Covered [first] (logged second) emptyView second ∧ ¬OnePer [second,first] := by
  refine ⟨both.2.2.1, both.2.2.2, ?_, conflict⟩
  intro h
  exact (by decide : first.digest ≠ second.digest) (agrees both.2.2.2 rfl (h first (by simp) rfl))

/-- The second check completed before the first queue write. Reading the
updated queue instead would stop the second disclosure, even with bad RPC data. -/
theorem race (v : View) (queued : first ∈ v.relayer) :
    Allowed (logged second) emptyView second ∧ ∀ l, ¬Allowed l v second := by
  refine ⟨both.2.2.2, ?_⟩
  intro l ok
  exact (missed (old := first) ok rfl (by decide)).2.2.1 queued

/-- Accurate nonce, no execution at this nonce. An omitted pending
confirmation is indistinguishable from an empty queue. -/
theorem pending_omitted :
    emptyView.nonce = first.nonce ∧ Allowed (logged second) emptyView second ∧
    ¬Allowed (logged second) { emptyView with relayer := [first] } second ∧
    ¬Allowed (logged second) { emptyView with service := [first] } second := by
  refine ⟨rfl, both.2.2.2, (race _ (by simp)).2 _, ?_⟩
  intro ok
  exact (missed (old := first) ok rfl (by decide)).2.2.2 (by simp)

/-- Raising the reported nonce above the requested nonce refuses the
request. There is no need to change the reported nonce in the examples. -/
theorem above (v : View) (high : first.nonce < v.nonce) (l : Log) : ¬Allowed l v second :=
  fun ok => Nat.not_le_of_lt high ok.current

theorem continuous :
    pay (logged first) second.digest = some (⟨10,4,[(0,123),(1,456)]⟩, 1) ∧
    pay (logged first) first.digest = some (logged first, 0) := by decide

theorem old_backup (bytes : List Nat) :
    retry [⟨first,bytes⟩] 10 123 = some ⟨first,bytes⟩ ∧
    retry [⟨first,bytes⟩] 10 456 = none ∧ retry [] 10 456 = none := by
  exact ⟨rfl,rfl,rfl⟩

end Flat.Safe.CoverageTests
