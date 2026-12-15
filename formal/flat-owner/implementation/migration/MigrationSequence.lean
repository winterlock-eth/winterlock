import FlatV.MigrationHandover

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

/-- A retirement mark excludes another successful configuration of this
profile, even if the caller changes manager or supplies new approval bytes. -/
theorem blocked (mark : words s d (mapSlot id 6) % 256 = 1)
    (next : Continues s d t c) (image : t.code = code) (fresh : Exec.FreshEntry t c)
    (fork : CoveredFork t.benvStat.fork) (sel : cdw t 0 / 2^224 = Config.selector)
    (target : Config.targetId t = id) {post : Devm} (run : Exec 0 t c (.ok post)) : False := by
  have clear := (Config.configure image fresh fork sel run).1.live
  rw [target,next.storage,mark] at clear
  contradiction

/-- After retirement, a further configuration can use the successor alone.
The next call must bring its own signed inputs and meet the normal branch
conditions, including a different target with a clear retirement mark. -/
theorem again (manager : Holds s d z r p) (next : Continues s d t c)
    (args : Change t c z r) (present : Present c p) (bit : cdw t 228 ≤ 1)
    (clear : words t c (mapSlot (Config.targetId t) 6) % 256 = 0)
    (sep : cdw t 228 ≠ 0 → Config.Separated (Config.targetId t))
    (available : cdw t 228 ≠ 0 → Catalog.Available t c (Config.targetId t)) :
    ∃ post, Success t c post ∧ Holds t post z r p :=
  args.execute (manager.resume next) present bit clear sep available

/-- The caller supplies the next signed frame for the storage produced at
each interruption point. Only external inputs, code and layout conditions
are supplied. The manager, profile and retirement checks are derived. -/
def FollowUp (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (p : Profile) :=
  ∀ d, Success s b d →
    ∃ t c, Continues s d t c ∧ Rotation t c z r (Config.targetId s) ∧
      Present c p ∧ Present c (Config.proposed s) ∧
      ∀ v, Success t c v →
        ∃ u k, Continues t v u k ∧ Change u k z (successor t c) ∧
          Present k (Config.proposed s) ∧ cdw u 228 = 0 ∧ Config.targetId u = r.id

/-- Three distinct implementation frames in a single storage domain.
Both configuration calls use the rotating row itself as survivor.
The last approval refers to the registration created by the middle call. -/
def Migrated (s : Sevm) (b : Devm) (z : Nat) (r : RowData) (p : Profile) :=
  ∃ d t c v u k w,
    Success s b d ∧ Holds s d z r p ∧ Admitted s d (Config.targetId s) (Config.proposed s) ∧
    Continues s d t c ∧ Rotation t c z r (Config.targetId s) ∧
    Success t c v ∧ Edit.Authorizations t c ∧
    Replaced t c v z r (Config.targetId s) (Config.proposed s) ∧
    Continues t v u k ∧ Change u k z (successor t c) ∧
    cdw u 228 = 0 ∧ Config.targetId u = r.id ∧ Success u k w ∧
    Holds u w z (successor t c) (Config.proposed s) ∧ words u w (mapSlot r.id 6) % 256 = 1

theorem migrate (first : Change s b z r) (manager : Holds s b z r p)
    (can : CanRotate r) (present : Present b p) (on : cdw s 228 = 1)
    (fresh : Catalog.Available s b (Config.targetId s)) (kind : (Config.proposed s).oneTime = false)
    (nz : Config.targetId s ≠ 0) (clear : words s b (mapSlot (Config.targetId s) 6) % 256 = 0)
    (sep : Config.Separated (Config.targetId s)) (inputs : FollowUp s b z r p) :
    Config.targetId s ≠ r.id ∧ Migrated s b z r p := by
  have different : Config.targetId s ≠ r.id := by
    intro same
    have unseen := fresh.fresh
    rw [same] at unseen
    exact unseen manager.admitted.gate.admitted
  obtain ⟨d,start,kept,admission⟩ := enable first manager present on clear sep fresh
  obtain ⟨t,c,link,edit,old,new,last⟩ := inputs d start
  obtain ⟨v,done,auth,replaced⟩ :=
    rotate edit (kept.resume link) can (admission.resume link) kind old new nz
  obtain ⟨u,k,h,off,active,flag,target⟩ := last v done
  obtain ⟨w,finish,survivor,mark⟩ :=
    retire off (replaced.current.resume h) active flag target
      (by rw [h.storage]; exact replaced.oldClear)
  exact ⟨different,d,t,c,v,u,k,w,start,kept,admission,link,edit,done,auth,replaced,
    h,off,flag,target,finish,survivor,mark⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
