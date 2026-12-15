import FlatV.MigrationVoid

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage MemberCall
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {x : MemberCall} {z : Nat} {r : RowData} {p : Profile}

/-- Later signed inputs can depend on the actual result returned by the
member, even when the transactions are in different blocks. -/
def MemberInputs (x : MemberCall) (z : Nat) (r : RowData) (p : Profile) :=
  ∀ d, Success x.s x.b d →
    ∃ y : MemberCall, Continues x.s d y.s y.b ∧ y.Ready ∧
      Rotation y.inner y.start z r (Config.targetId x.inner) ∧
      Present y.start p ∧ Present y.start (Config.proposed x.inner) ∧
      ∀ v, Success y.s y.b v →
        ∃ u : MemberCall, Continues y.s v u.s u.b ∧ u.Ready ∧
          Change u.inner u.start z (successor y.inner y.start) ∧
          Present u.start (Config.proposed x.inner) ∧ cdw u.inner 228 = 0 ∧
          Config.targetId u.inner = r.id

/-- Each interruption point records the outer proxy result, its manager,
and the exact delegated execution that produced that state. -/
def MemberMigrated (x : MemberCall) (z : Nat) (r : RowData) (p : Profile) :=
  ∃ y u : MemberCall, ∃ a d b v c w,
    x.Ready ∧ x.Delivered a d ∧ Holds x.s d z r p ∧
    Admitted x.s d (Config.targetId x.inner) (Config.proposed x.inner) ∧
    Continues x.s d y.s y.b ∧ y.Ready ∧
    Rotation y.inner y.start z r (Config.targetId x.inner) ∧
    y.Delivered b v ∧ Edit.Authorizations y.inner y.start ∧
    Replaced y.inner y.start b z r (Config.targetId x.inner) (Config.proposed x.inner) ∧
    Holds y.s v z (successor y.inner y.start) (Config.proposed x.inner) ∧
    Continues y.s v u.s u.b ∧ u.Ready ∧
    Change u.inner u.start z (successor y.inner y.start) ∧
    cdw u.inner 228 = 0 ∧ Config.targetId u.inner = r.id ∧ u.Delivered c w ∧
    Holds u.s w z (successor y.inner y.start) (Config.proposed x.inner) ∧
    words u.s w (mapSlot r.id 6) % 256 = 1

theorem member_migrate (ok : x.Ready)
    (first : Change x.inner x.start z r) (manager : Holds x.s x.b z r p)
    (can : CanRotate r) (present : Present x.start p) (on : cdw x.inner 228 = 1)
    (fresh : Catalog.Available x.inner x.start (Config.targetId x.inner))
    (kind : (Config.proposed x.inner).oneTime = false) (nz : Config.targetId x.inner ≠ 0)
    (clear : words x.s x.b (mapSlot (Config.targetId x.inner) 6) % 256 = 0)
    (sep : Config.Separated (Config.targetId x.inner)) (inputs : MemberInputs x z r p) :
    Config.targetId x.inner ≠ r.id ∧ MemberMigrated x z r p := by
  have initial := manager.resume x.enter
  have different : Config.targetId x.inner ≠ r.id := by
    intro same
    have unseen := fresh.fresh
    rw [same] at unseen
    exact unseen initial.admitted.gate.admitted
  obtain ⟨a,start,kept,admission⟩ := enable first initial present on clear sep fresh
  obtain ⟨d,hx⟩ := deliver ok first.call (by decide) (config_void first.call) start
  obtain ⟨y,xy,readyY,edit,old,new,last⟩ := inputs d hx.proxyRun
  have link := hx.next (y := y) xy
  obtain ⟨b,done,auth,replaced⟩ :=
    rotate edit (kept.resume link) can (admission.resume link) kind old new nz
  obtain ⟨v,hy⟩ := deliver readyY edit.call (by decide) (edit_void edit.call) done
  obtain ⟨u,yu,readyU,off,active,flag,target⟩ := last v hy.proxyRun
  have h := hy.next (y := u) yu
  obtain ⟨c,finish,survivor,mark⟩ :=
    retire off (replaced.current.resume h) active flag target
      (by rw [h.storage]; exact replaced.oldClear)
  obtain ⟨w,hu⟩ := deliver readyU off.call (by decide) (config_void off.call) finish
  exact ⟨different,y,u,a,d,b,v,c,w,ok,hx,kept.resume hx.exit,admission.resume hx.exit,
    xy,readyY,edit,hy,auth,replaced,replaced.current.resume hy.exit,yu,readyU,off,
    flag,target,hu,survivor.resume hu.exit,by rw [hu.exit.storage]; exact mark⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
