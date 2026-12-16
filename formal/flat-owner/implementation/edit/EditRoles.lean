import FlatV.EditMember

/-! Results about one edit's roles and trace, at PC 0 of the implementation and in a member's
delegated frame. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

/-- The installing branch's trace from the state `o` `_install` started at: the stamp written to the
target row is nonzero, and the call appends exactly the two events that carry it. -/
def Logged (s : Sevm) (b o d : Devm) : Prop :=
  ∃ c v, installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
      (factHash 1 (lookup s b 4).id) (acceptance s) ≠ 0 ∧
    RowWords s c v (cdw s 36) (keyWord s 68)
      (installStamp s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
        (factHash 1 (lookup s b 4).id) (acceptance s))
      (eraWord (sto c s.currentTarget)) (headOf s o (cdw s 36)).epoch ∧
    d.logs = b.logs ++ installLogs s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36)) (lookup s b 4).stamp
      (factHash 1 (lookup s b 4).id) (acceptance s)

/-- A returning installation or replacement appends exactly two logs. Both carry the nonzero stamp
written to the row. The plan and head in the context are those `_install` read after the verifier
calls, without layout premises. -/
theorem edit_install_trace (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    ∃ o, Alike o b ∧ Logged s b o d := by
  obtain ⟨o, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨c, v, _, _, _, stamp, rows, _, _, logs, _, _⟩ := r.install
  exact ⟨o, r.alike, c, v, stamp, rows, by rw [logs, r.logs]⟩

/-- Which proof slices received a positive response depends on the one-time flag of the submitted
profile, read from storage at entry: the grant always, the possession proof exactly for a reusable
key (otherwise its slice is empty). -/
theorem edit_proofs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ Answer s b ∧
      if oneTimeByte s b (keyWord s 68 0) = 0 then Possession s b else sliceLen s 292 = 0 := by
  obtain ⟨now, _, answer⟩ := edit_grant image fresh fork sel run
  obtain ⟨_, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨x, alike, valid⟩ := r.valid
  have byte : oneTimeByte s x (keyWord s 68 0) = oneTimeByte s b (keyWord s 68 0) := by
    unfold oneTimeByte
    rw [alike.sto]
  have pos := r.possession
  refine ⟨now, answer, ?_⟩
  rcases valid.kind with ⟨one, lo, _⟩ | ⟨zero, flat, _⟩
  · rw [byte] at one
    rw [ite_eq_right one]
    rw [ite_eq_right (Nat.pos_iff_ne_zero.mp lo)] at pos
    exact pos
  · rw [byte] at zero
    rw [ite_eq_left zero]
    rw [ite_eq_left flat] at pos
    exact pos.1

/-- A self-rotation is necessarily reusable. Its prior topic and grant fact use the old target row;
both stamp topics use the new live row. -/
theorem edit_rotation_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (self : cdw s 4 = cdw s 36) (sep : Separated s b)
    (run : Exec 0 s b (.ok d)) :
    oneTimeByte s b (keyWord s 68 0) = 0 ∧ ∃ o c, Alike o b ∧
      d.logs = b.logs ++ [installedLog s (Nat.toB256 (lookup s d 36).stamp) (Nat.toB256 (lookup s b 36).stamp)
        (Nat.toB256 (installContext s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36))))
        (Nat.toB256 (factHash 1 (lookup s b 36).id)) (Nat.toB256 (factHash 2 (keyWord s 68 0))),
        writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 (lookup s d 36).stamp) (toU8 (editKeyBytes s))] := by
  have allowed := edit_permission image fresh fork sel run
  simp only [Allowed, ite_eq_left self] at allowed
  obtain ⟨rot, mask, _⟩ := allowed
  obtain ⟨_, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨x, alike, valid⟩ := r.valid
  have byte : oneTimeByte s x (keyWord s 68 0) = oneTimeByte s b (keyWord s 68 0) := by
    unfold oneTimeByte
    rw [alike.sto]
  rcases valid.kind with ⟨_, _, _, tx, _⟩ | ⟨zero, flat, _⟩
  · exfalso
    apply rot
    rw [← mask, tx]
    decide
  rw [byte] at zero
  refine ⟨zero, ?_⟩
  obtain ⟨o, c2, al, logs, look, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  refine ⟨o, c2, al, ?_⟩
  have st : (liveRow s b c2 o).stamp = installStamp s c2 (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36))
      (lookup s b 4).stamp (factHash 1 (lookup s b 4).id) (acceptance s) := rfl
  have acc : acceptance s = factHash 2 (keyWord s 68 0) := by
    unfold acceptance
    rw [ite_eq_left flat]
  have same : lookup s b 4 = lookup s b 36 := by
    unfold lookup
    rw [self]
  rw [logs, look, st, acc, same]
  rfl

/-- A successful self-replacement, even by a manager, requires the ROTATE bit and keeps the
permission mask and scope of the row. -/
theorem edit_rotation (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (nz : keyWord s 68 0 ≠ 0) (self : cdw s 4 = cdw s 36) (run : Exec 0 s b (.ok d)) :
    (lookup s b 4).rights &&& 2 ≠ 0 ∧ (lookup s d 36).rights = (lookup s b 4).rights ∧
      (lookup s d 36).scope = (lookup s b 4).scope := by
  have allowed := edit_permission image fresh fork sel run
  simp only [Allowed, ite_eq_left self] at allowed
  obtain ⟨rot, mask, account⟩ := allowed
  obtain ⟨o, c2, _, _, look, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  rw [look]
  exact ⟨rot, mask, account⟩

/-- A non-manager installing another row can only issue a one-time transaction key for one account
in its own group, into an empty row, without a possession proof. -/
theorem edit_delegation (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (sep : Separated s b)
    (nz : keyWord s 68 0 ≠ 0) (other : cdw s 4 ≠ cdw s 36)
    (limited : (lookup s b 4).rights &&& 1 = 0) (run : Exec 0 s b (.ok d)) :
    cdw s 4 / 2^64 = cdw s 36 / 2^64 ∧ (lookup s b 36).stamp = 0 ∧ (lookup s b 4).rights &&& 12 = 12 ∧
      0 < (lookup s d 36).height ∧ (lookup s d 36).height ≤ 64 ∧ (lookup s d 36).rights = 8 ∧
      (lookup s d 36).scope ≠ 0 ∧ ((lookup s b 4).scope = 0 ∨ (lookup s d 36).scope = (lookup s b 4).scope) ∧
      oneTimeByte s b (lookup s d 36).id ≠ 0 ∧ sliceLen s 292 = 0 := by
  have ok := edit_permission image fresh fork sel run
  simp only [Allowed, ite_eq_right other] at ok
  obtain ⟨group, empty, tree, tx, scopeOk⟩ := ok.resolve_left (fun h => h limited)
  obtain ⟨_, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨x, alike, valid⟩ := r.valid
  have byte : oneTimeByte s x (keyWord s 68 0) = oneTimeByte s b (keyWord s 68 0) := by
    unfold oneTimeByte
    rw [alike.sto]
  have pos := r.possession
  rw [ite_eq_right tree] at pos
  obtain ⟨o, c2, _, _, look, _⟩ := (edit_live image fresh fork sel nz sep run).1.live
  rcases valid.kind with ⟨one, lo, hi, mask, addr, _⟩ | ⟨_, zero, _⟩
  · rw [byte] at one
    rw [look]
    exact ⟨group, empty, tx, lo, hi, mask, Nat.pos_iff_ne_zero.mp addr, scopeOk, one, pos⟩
  exact (tree zero).elim

open FlatProxy
open OwnerEvm.Proxy (Runs)

/-- Specialize to a clean delegated run of the pinned implementation. The permission lookup uses
the member's storage. The checks and the branch's effect are stated for the delegated frame; its
events are emitted at the member and follow the member's existing logs. -/
theorem member_edit {raw : Devm} {g : Nat} {key : B256}
    (image : s.code = FlatProxy.runtime key) (target : b.state.getCode implementation.toAdr = code)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : b.stack = [] ∧ b.memory = .empty ∧ b.returnData = [] ∧ b.error = none)
    (bound : s.data.length < 2 ^ 256) (gasWord : g < 2 ^ 256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (sel : cdw s 0 / 2^224 = selector)
    (run : Runs 0 (initSevm (child body s b g)) (initDevm (child body s b g)) (.ok raw))
    (clean : raw.error = none) (size : raw.output.length < 2 ^ 256)
    (budget : afterCost (inputMem s) raw.output true ≤ (parent s b g).gasLeft + raw.gasLeft) :
    ∃ post, Runs 0 s b (.ok post) ∧ post.output = raw.output ∧ post.error = none ∧
      s.benvStat.time.toNat ≤ grantDeadline s ∧ Allowed s b ∧
      Answer (initSevm (child body s b g)) (initDevm (child body s b g)) ∧
      Survivor (initSevm (child body s b g)) post ∧
      (keyWord s 68 0 = 0 →
        (∃ o, Removed (initSevm (child body s b g)) (initDevm (child body s b g)) o raw) ∧
        post.logs = b.logs ++ [deletedLog s]) ∧
      (keyWord s 68 0 ≠ 0 →
        ∃ o, Applied (initSevm (child body s b g)) (initDevm (child body s b g)) o raw ∧
          ∃ c, post.logs = b.logs ++ installLogs s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36))
            (lookup s b 4).stamp (factHash 1 (lookup s b 4).id) (acceptance s)) := by
  obtain ⟨post,exec,output,state,err,logs⟩ := FlatProxy.forward (body:=body) (ok:=true) (raw:=raw)
    image target fork depth fresh bound gasWord gas paid run (fun _ => clean) size budget
  change post.logs = b.logs ++ raw.logs at logs
  change post.state = raw.state at state
  have initial : (initDevm (child body s b g)).logs = [] := initDevm_logs fork.rules_stateGas_none
  obtain ⟨now, _, allowed, answer, survivor, removed, applied⟩ :=
    edit_reach (s := initSevm (child body s b g)) (b := initDevm (child body s b g)) rfl ⟨rfl,rfl⟩ fork sel run.some
  refine ⟨post, exec, output, err, now, allowed, answer, (Survivor.state state).mpr survivor, ?_, ?_⟩
  · intro zero
    obtain ⟨o, r⟩ := removed zero
    refine ⟨⟨o, r⟩, ?_⟩
    rw [logs, r.logs, initial, List.nil_append]
    rfl
  · intro nz
    obtain ⟨o, r⟩ := applied nz
    obtain ⟨c, _, _, _, _, _, _, _, _, ilogs, _, _⟩ := r.install
    refine ⟨o, r, c, ?_⟩
    rw [logs, ilogs, r.logs, initial, List.nil_append]
    rfl

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_install_trace
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_proofs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rotation_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_rotation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delegation
#print axioms Blanc.Lift.FlatSafeOwner.Edit.member_edit
