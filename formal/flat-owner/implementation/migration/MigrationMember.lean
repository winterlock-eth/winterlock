import FlatV.MigrationVoid

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage MemberCall
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {x : MemberCall} {z : Nat} {r : RowData} {p : Profile}

/-- Later signed inputs can depend on the actual result returned by the
member, even when the transactions are in different blocks. -/
def MemberInputs (x : MemberCall) (z : Nat) (r : RowData) :=
  ∀ d, Success x.s x.b d →
    ∃ y : MemberCall, Continues x.s d y.s y.b ∧ y.Ready ∧
      Rotation y.inner y.start z r (Config.targetId x.inner) ∧
      PresentFor y.start (Config.targetId x.inner) (enabledProfile x.inner) ∧
      ∀ v, Success y.s y.b v →
        ∃ u : MemberCall, Continues y.s v u.s u.b ∧ u.Ready ∧
          Change u.inner u.start z (rowView y.s v z) ∧
          PresentFor u.start (Config.targetId x.inner) (enabledProfile x.inner) ∧ cdw u.inner 228 = 0 ∧
          Config.targetId u.inner = r.id

/-- Each interruption point records the outer proxy result, its manager,
and the exact delegated execution that produced that state. -/
def MemberMigrated (x : MemberCall) (z : Nat) (r : RowData) (p : Profile) :=
  ∃ y u : MemberCall, ∃ a d b v c w,
    x.Ready ∧ x.Delivered a d ∧ Holds x.s d z r p ∧
    Admitted x.s d (Config.targetId x.inner) (enabledProfile x.inner) ∧
    Continues x.s d y.s y.b ∧ y.Ready ∧
    Rotation y.inner y.start z r (Config.targetId x.inner) ∧
    y.Delivered b v ∧ Edit.Answer y.inner y.start ∧
    Replaced y.inner y.start b z r (Config.targetId x.inner) (enabledProfile x.inner) ∧
    Holds y.s v z (rowView y.s v z) (enabledProfile x.inner) ∧
    Continues y.s v u.s u.b ∧ u.Ready ∧
    Change u.inner u.start z (rowView y.s v z) ∧
    cdw u.inner 228 = 0 ∧ Config.targetId u.inner = r.id ∧ u.Delivered c w ∧
    Holds u.s w z (rowView y.s v z) (enabledProfile x.inner) ∧
    words u.s w (mapSlot r.id 5) / 2^64 % 256 = 1

theorem member_migrate (ok : x.Ready)
    (first : Change x.inner x.start z r) (manager : Holds x.s x.b z r p)
    (can : CanRotate r) (present : PresentFor x.start r.id p) (on : cdw x.inner 228 = 1)
    (clear : words x.s x.b (mapSlot (Config.targetId x.inner) 5) / 2^64 % 256 = 0)
    (sep : Config.Separated (Config.targetId x.inner))
    (fresh : ¬ admittedFlag (words x.s x.b) (Config.targetId x.inner))
    (available : PresentFor x.start (Config.targetId x.inner) (Config.proposed x.inner))
    (dependency : builtinCode (Config.targetId x.inner) ≠ 0 →
      (x.start.getCode (Nat.toB256 (Config.proposed x.inner).dependency).toAdr).toList ≠ [])
    (kind : (enabledProfile x.inner).oneTime = false) (nz : Config.targetId x.inner ≠ 0)
    (inputs : MemberInputs x z r) :
    Config.targetId x.inner ≠ r.id ∧ MemberMigrated x z r p := by
  have initial := manager.resume x.enter
  have different : Config.targetId x.inner ≠ r.id := by
    intro same
    rw [same] at fresh
    exact fresh manager.admitted.gate.admitted
  obtain ⟨a, start, kept, admission⟩ :=
    enable first initial present on (by rw [x.enter.storage]; exact clear) sep
      (by rw [x.enter.storage]; exact fresh) available dependency
  obtain ⟨d, hx⟩ := deliver ok first.call (by decide) (config_void first.call) start
  obtain ⟨y, xy, readyY, edit, new, last⟩ := inputs d hx.proxyRun
  have link := hx.next (y := y) xy
  obtain ⟨b, done, answer, replaced⟩ :=
    rotate edit (kept.resume link) can (admission.resume link) kind new nz
  obtain ⟨v, hy⟩ := deliver readyY edit.call (by decide) (edit_void edit.call) done
  obtain ⟨u, yu, readyU, off, newer, flag, target⟩ := last v hy.proxyRun
  have h := hy.next (y := u) yu
  have row : rowView y.s v z = rowView y.inner b z := rowView_resume hy.exit z
  rw [row] at off
  obtain ⟨c, finish, survivor, mark⟩ :=
    retire off (replaced.current.resume h) (by rw [replaced.profileId]; exact newer) flag target
      (by rw [h.storage]; exact replaced.oldClear)
  obtain ⟨w, hu⟩ := deliver readyU off.call (by decide) (config_void off.call) finish
  refine ⟨different, y, u, a, d, b, v, c, w, ok, hx, kept.resume hx.exit, admission.resume hx.exit,
    xy, readyY, edit, hy, answer, replaced, ?_, yu, readyU, ?_, flag, target, hu, ?_, ?_⟩
  · rw [row]; exact replaced.current.resume hy.exit
  · rw [row]; exact off
  · rw [row]; exact survivor.resume hu.exit
  · rw [hu.exit.storage]; exact mark

/-- `member_migrate` for the switch from the built-in leanSPHINCS-f to the built-in
original leanSPHINCS (the Safe regression test's switch). -/
theorem member_migrate_original (ok : x.Ready)
    (first : Change x.inner x.start z r) (manager : Holds x.s x.b z r p)
    (can : CanRotate r) (present : PresentFor x.start r.id p) (on : cdw x.inner 228 = 1)
    (target : Config.targetId x.inner = originalId)
    (clear : words x.s x.b (mapSlot originalId 5) / 2^64 % 256 = 0)
    (sep : Config.Separated originalId)
    (fresh : ¬ admittedFlag (words x.s x.b) originalId)
    (available : PresentFor x.start originalId (Config.proposed x.inner))
    (dependency : (x.start.getCode (Nat.toB256 (Config.proposed x.inner).dependency).toAdr).toList ≠ [])
    (inputs : MemberInputs x z r) :
    originalId ≠ r.id ∧ enabledProfile x.inner = builtinProfile 2 ∧ MemberMigrated x z r p := by
  have code2 : builtinCode originalId = 2 := by decide
  have prof : enabledProfile x.inner = builtinProfile 2 := by
    unfold enabledProfile
    rw [target, code2, ite_eq_right (by decide)]
  rw [← target] at clear sep fresh available
  obtain ⟨ne, done⟩ := member_migrate ok first manager can present on clear sep fresh available
    (fun _ => dependency) (by rw [prof]; decide) (by rw [target]; decide) inputs
  exact ⟨by rw [← target]; exact ne, prof, done⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
