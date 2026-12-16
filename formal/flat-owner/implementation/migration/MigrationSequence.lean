import FlatV.MigrationHandover

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

/-- A retirement mark excludes another successful configuration of this
profile, even if the caller changes manager or supplies new approval bytes. -/
theorem blocked (mark : words s d (mapSlot id 5) / 2^64 % 256 = 1)
    (next : Continues s d t c) (image : t.code = code) (fresh : Exec.FreshEntry t c)
    (fork : CoveredFork t.benvStat.fork) (sel : cdw t 0 / 2^224 = Config.selector)
    (target : Config.targetId t = id) {post : Devm} (run : Exec 0 t c (.ok post)) : False := by
  have clear := (Config.configure image fresh fork sel run).1.unretired
  have w : sto c t.currentTarget = sto d s.currentTarget := next.storage
  rw [target, w] at clear
  unfold words at mark
  omega

/-- After retirement, a further configuration can use the successor alone.
The next call must bring its own signed inputs and meet the normal branch
conditions, including a target whose retirement byte is clear. -/
theorem again (manager : Holds s d z r p) (next : Continues s d t c)
    (args : Change t c z r) (present : PresentFor c r.id p)
    (clear : words t c (mapSlot (Config.targetId t) 5) / 2^64 % 256 = 0)
    (fresh : cdw t 228 ≠ 0 → ¬ admittedFlag (words t c) (Config.targetId t))
    (available : cdw t 228 ≠ 0 → PresentFor c (Config.targetId t) (Config.proposed t))
    (dependency : cdw t 228 ≠ 0 → builtinCode (Config.targetId t) ≠ 0 →
      (c.getCode (Nat.toB256 (Config.proposed t).dependency).toAdr).toList ≠ []) :
    ∃ post, Success t c post ∧ Holds t post z r p :=
  args.execute (manager.resume next) present clear fresh available dependency

/-- The caller supplies the next signed frame for the storage produced at
each interruption point. Only external inputs, code and layout conditions
are supplied. The manager, profile and retirement checks are derived. -/
def FollowUp (s : Sevm) (b : Devm) (z : Nat) (r : RowData) :=
  ∀ d, Success s b d →
    ∃ t c, Continues s d t c ∧ Rotation t c z r (Config.targetId s) ∧
      PresentFor c (Config.targetId s) (enabledProfile s) ∧
      ∀ v, Success t c v →
        ∃ u k, Continues t v u k ∧ Change u k z (rowView t v z) ∧
          PresentFor k (Config.targetId s) (enabledProfile s) ∧ cdw u 228 = 0 ∧ Config.targetId u = r.id

/-- Three distinct implementation frames in a single storage domain.
Both configuration calls use the rotating row itself as survivor.
The last approval is signed with the key the middle call installed. -/
def Migrated (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (p : Profile) :=
  ∃ d t c v u k w,
    Success s b d ∧ Holds s d z r p ∧ Admitted s d (Config.targetId s) (enabledProfile s) ∧
    Continues s d t c ∧ Rotation t c z r (Config.targetId s) ∧
    Success t c v ∧ Edit.Answer t c ∧
    Replaced t c v z r (Config.targetId s) (enabledProfile s) ∧
    Continues t v u k ∧ Change u k z (rowView t v z) ∧
    cdw u 228 = 0 ∧ Config.targetId u = r.id ∧ Success u k w ∧
    Holds u w z (rowView t v z) (enabledProfile s) ∧ words u w (mapSlot r.id 5) / 2^64 % 256 = 1

/-- Enable the new scheme, rotate the manager row to a key of it, retire the old
scheme. -/
theorem migrate (first : Change s b z r) (manager : Holds s b z r p)
    (can : CanRotate r) (present : PresentFor b r.id p) (on : cdw s 228 = 1)
    (clear : words s b (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0)
    (sep : Config.Separated (Config.targetId s))
    (fresh : ¬ admittedFlag (words s b) (Config.targetId s))
    (available : PresentFor b (Config.targetId s) (Config.proposed s))
    (dependency : builtinCode (Config.targetId s) ≠ 0 →
      (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ [])
    (kind : (enabledProfile s).oneTime = false) (nz : Config.targetId s ≠ 0)
    (inputs : FollowUp s b z r) :
    Config.targetId s ≠ r.id ∧ Migrated s b z r p := by
  have different : Config.targetId s ≠ r.id := by
    intro same
    rw [same] at fresh
    exact fresh manager.admitted.gate.admitted
  obtain ⟨d, start, kept, admission⟩ := enable first manager present on clear sep fresh available dependency
  obtain ⟨t, c, link, edit, new, last⟩ := inputs d start
  obtain ⟨v, done, answer, replaced⟩ :=
    rotate edit (kept.resume link) can (admission.resume link) kind new nz
  obtain ⟨u, k, h, change, newer, off, target⟩ := last v done
  obtain ⟨w, finish, survivor, mark⟩ :=
    retire change (replaced.current.resume h) (by rw [replaced.profileId]; exact newer) off target
      (by rw [h.storage]; exact replaced.oldClear)
  exact ⟨different, d, t, c, v, u, k, w, start, kept, admission, link, edit, done, answer, replaced,
    h, change, off, target, finish, survivor, mark⟩

/-- The Safe regression test's switch, from the built-in leanSPHINCS-f to the built-in
original leanSPHINCS: the enabled profile is the built-in one, which is reusable and has
a nonzero ID. The walks come from `VerifyWalk.lsf` (the enable approval and the grant)
and `VerifyWalk.original` (the possession proof and the retire approval). -/
theorem migrate_original (first : Change s b z r) (manager : Holds s b z r p)
    (can : CanRotate r) (present : PresentFor b r.id p) (on : cdw s 228 = 1)
    (target : Config.targetId s = originalId)
    (clear : words s b (mapSlot originalId 5) / 2^64 % 256 = 0)
    (sep : Config.Separated originalId)
    (fresh : ¬ admittedFlag (words s b) originalId)
    (available : PresentFor b originalId (Config.proposed s))
    (dependency : (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ [])
    (inputs : FollowUp s b z r) :
    originalId ≠ r.id ∧ enabledProfile s = builtinProfile 2 ∧ Migrated s b z r p := by
  have code2 : builtinCode originalId = 2 := by decide
  have prof : enabledProfile s = builtinProfile 2 := by
    unfold enabledProfile
    rw [target, code2, ite_eq_right (by decide)]
  rw [← target] at clear sep fresh available
  obtain ⟨ne, done⟩ := migrate first manager can present on clear sep fresh available (fun _ => dependency)
    (by rw [prof]; decide) (by rw [target]; decide) inputs
  exact ⟨by rw [← target]; exact ne, prof, done⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
