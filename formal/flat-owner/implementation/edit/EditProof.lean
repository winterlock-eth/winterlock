import FlatV.EditReach

/-! Results for a successful external call of `edit` (selector 0xf61a85ee). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm}

theorem profile_word (s : Sevm) : keyWord s 68 0 = cdw s 68 := rfl

theorem Answer.state {a : Devm} (h : a.state = b.state) : Answer s a ↔ Answer s b := by
  unfold Answer
  rw [lookup_state h, editHash_state h]
  constructor
  · rintro ⟨row, m, x, y, f1, st, at1, ver⟩
    exact ⟨row, m, x, y, f1, st.trans h, at1, ver⟩
  · rintro ⟨row, m, x, y, f1, st, at1, ver⟩
    exact ⟨row, m, x, y, f1, st.trans h.symm, at1, ver⟩

theorem Possession.state {a : Devm} (h : a.state = b.state) (p : Possession s a) : Possession s b := by
  obtain ⟨row, m, K, al, lo, key, ver⟩ := p
  exact ⟨row, m, K, (Alike.of_state h).trans al, lo, key, ver⟩

theorem Removed.transport {b' o raw : Devm} (h : Removed s b' o raw) (hb : b'.state = b.state)
    (lb : b'.logs = b.logs) (hd : d.state = raw.state) (ld : d.logs = raw.logs) : Removed s b o d := by
  obtain ⟨occ, proof, fits, hash, al, ⟨c, v, w, adv, cnt, rows, date, root⟩, logs⟩ := h
  refine ⟨by rw [← lookup_state hb]; exact occ, proof, fits, hash, (Alike.of_state hb).trans al,
    ⟨c, v, w, adv, cnt, rows, date, root.transport hd⟩, ?_⟩
  rw [ld, logs, lb]

theorem Applied.transport {b' o raw : Devm} (h : Applied s b' o raw) (hb : b'.state = b.state)
    (lb : b'.logs = b.logs) (hd : d.state = raw.state) (ld : d.logs = raw.logs) : Applied s b o d := by
  obtain ⟨⟨checked, alc, valid⟩, height, pos, fits, auth, al, logs, inst⟩ := h
  refine ⟨⟨checked, (Alike.of_state hb).trans alc, valid⟩, height, ?_, fits, by rw [← lookup_state hb]; exact auth,
    (Alike.of_state hb).trans al, by rw [logs, lb], ?_⟩
  · split
    · next z =>
      rw [ite_eq_left z] at pos
      exact ⟨pos.1.state hb, pos.2⟩
    · next z =>
      rw [ite_eq_right z] at pos
      exact pos
  · rw [← lookup_state hb]
    exact inst.transport hd ld

/-- Everything a successful call establishes, over the entry state `b` and the final state `d`. -/
theorem edit_reach (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧ Allowed s b ∧ Answer s b ∧
    Survivor s d ∧ (keyWord s 68 0 = 0 → ∃ o, Removed s b o d) ∧
    (keyWord s 68 0 ≠ 0 → ∃ o, Applied s b o d) := by
  obtain ⟨b', _, M, _, _, raw, hb, hd, lb, ld, _, _, _, _, hs, ht, hsur, _, _, _, start, body⟩ :=
    dispatchFull image fresh sel run
  have room := start editSpace (by
    unfold editSpace joinSpace deleteSpace installSpace advanceSpace managerSpace editDigestSpace verifySpace
    decide)
  obtain ⟨now, dl, allowed, answer, surv, del, ins, _⟩ := reach fork hs ht hsur room body
  refine ⟨now, dl, (Allowed.state hb).mp allowed, (Answer.state hb).mp answer,
    (Survivor.state hd).mpr surv, fun z => ?_, fun nz => ?_⟩
  · obtain ⟨o, r⟩ := del z
    exact ⟨o, r.transport hb lb hd ld⟩
  · obtain ⟨o, r⟩ := ins nz
    exact ⟨o, r.transport hb lb hd ld⟩

/-- What the proofs bound and keep: the signer, target and survivor rows below `2^128`, the two
offset words below `2^64`, both proof slices within the word size (the grant's given calldata
shorter than `2^256`), and every nonempty code of the entry state, the owner's included. -/
theorem edit_bounds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧ cdw s 260 < 2^64 ∧ cdw s 292 < 2^64 ∧
    (s.data.length < 2^256 → (grantPtr s).toNat + (grantLen s).toNat < 2^256) ∧
    (slicePtr s 292).toNat + (sliceLen s 292).toNat < 2^256 ∧
    ∀ z, (b.getCode z).toList ≠ [] → d.getCode z = b.getCode z := by
  obtain ⟨b', _, M, _, _, raw, hb, hd, _, _, _, _, _, _, hs, ht, hsur, h260, h292, pspan, start, body⟩ :=
    dispatchFull image fresh sel run
  have room := start editSpace (by
    unfold editSpace joinSpace deleteSpace installSpace advanceSpace managerSpace editDigestSpace verifySpace
    decide)
  obtain ⟨_, _, _, _, _, _, _, code, gspan⟩ := reach fork hs ht hsur room body
  refine ⟨hs, ht, hsur, h260, h292, gspan, pspan, fun z hz => ?_⟩
  have hz' : (b'.getCode z).toList ≠ [] := by rw [getCode_of_state hb z]; exact hz
  rw [getCode_of_state hd z, code z hz', getCode_of_state hb z]

/-- The signer may write the target (`_allowed`, over `rowAt` as of the call). -/
theorem edit_permission (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    Allowed s b :=
  (edit_reach image fresh fork sel run).2.2.1

/-- The grant: not expired, and the verifier accepted the edit statement (role 0, ending with the
grant's deadline) for the signer's key. -/
theorem edit_grant (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    s.benvStat.time.toNat ≤ grantDeadline s ∧ grantDeadline s < 2^64 ∧ Answer s b :=
  let r := edit_reach image fresh fork sel run
  ⟨r.1, r.2.1, r.2.2.2.1⟩

theorem edit_survivor (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    Survivor s d :=
  (edit_reach image fresh fork sel run).2.2.2.2.1

/-- An install: checks on `next`, both proofs, and `_install`'s full effect from the state `o`
after the verifier calls. -/
theorem edit_path (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    ∃ o, Applied s b o d :=
  (edit_reach image fresh fork sel run).2.2.2.2.2.2 nz

theorem edit_delete (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) :
    ∃ o, Removed s b o d :=
  (edit_reach image fresh fork sel run).2.2.2.2.2.1 zero

theorem edit_delete_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (zero : keyWord s 68 0 = 0) (run : Exec 0 s b (.ok d)) :
    d.logs = b.logs ++ [deletedLog s] := by
  obtain ⟨_, r⟩ := edit_delete image fresh fork sel zero run
  exact r.logs

/-- The two events of an install, over the head and plan as `_install` read them. -/
theorem edit_install_logs (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    ∃ o c, Alike o b ∧ d.logs = b.logs ++ installLogs s c (cdw s 36) (keyWord s 68) (headOf s o (cdw s 36))
      (lookup s b 4).stamp (factHash 1 (lookup s b 4).id) (acceptance s) := by
  obtain ⟨o, r⟩ := edit_path image fresh fork sel nz run
  obtain ⟨c, _, _, _, _, _, _, _, _, logs, _, _⟩ := r.install
  exact ⟨o, c, r.alike, by rw [logs, r.logs]⟩

/-- What the install relied on: the issuer's fact, and for an `ots` key (height 0) the possession
proof and its acceptance fact; otherwise an empty possession proof. -/
theorem edit_install_facts (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = selector)
    (nz : keyWord s 68 0 ≠ 0) (run : Exec 0 s b (.ok d)) :
    factHash 1 (lookup s b 4).id ≠ 0 ∧
    if keyWord s 68 128 = 0 then
      acceptance s = factHash 2 (keyWord s 68 0) ∧ acceptance s ≠ 0 ∧ Possession s b
    else acceptance s = 0 ∧ sliceLen s 292 = 0 := by
  obtain ⟨o, r⟩ := edit_path image fresh fork sel nz run
  refine ⟨r.authority, ?_⟩
  have pos := r.possession
  unfold acceptance
  split
  · next z =>
    rw [ite_eq_left z] at pos
    exact ⟨rfl, pos.2, pos.1⟩
  · next z =>
    rw [ite_eq_right z] at pos
    exact ⟨rfl, pos⟩

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_reach
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_bounds
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_permission
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_grant
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_survivor
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_path
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_delete_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_install_logs
#print axioms Blanc.Lift.FlatSafeOwner.Edit.edit_install_facts
