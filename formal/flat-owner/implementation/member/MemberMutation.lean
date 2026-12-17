import FlatV.MemberVoid
import FlatV.LiveRetire
import FlatV.CatalogSuccess
import FlatV.UpdateSuccess
import FlatV.RecoverSuccess

/-! The four mutations at the member's entry: each implementation-entry result in the
delegated frame, relayed by the proxy (`void_relay`). The selector and value premises are
stated on the member's call. Each method's readiness premise (`ReadyRetirement`,
`Catalog.Ready`, `Update.Prepared`, `Recover.Prepared`) and its conclusion are stated on the
delegated frame (`MemberCall.inner`, `MemberCall.start`, the implementation's run `raw`),
because they include the verifier walks, called from there. The member's run ends with the
implementation's world state and appends its logs, with empty output and no error, and it is
unique. Each gas premise is
the implementation's bound with the proxy's overhead for an empty answer (`memberGas`). -/

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward FlatProxy Migration MemberCall
open Flat.Storage (builtinCode builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {x : MemberCall}

/-- `Live.retire_succeeds` at the member's entry. -/
theorem retire_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (sel : cdw x.s 0 / 2^224 = retireSelector) (ready : ReadyRetirement x.inner x.start)
    (gas : memberGas x.s x.b 3590000 0 ≤ x.b.gasLeft) :
    ∃ raw post, Nonempty (Exec 0 x.inner x.start (.ok raw)) ∧ Retired x.inner x.start raw ∧
      Checks x.inner x.start raw ∧ Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.state = raw.state ∧
      post.logs = x.b.logs ++ raw.logs ∧
      post.output = [] ∧ post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨-, fuel, -, -⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, retired, checks, -⟩ :=
    Live.retire_succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value sel ready fuel
  obtain ⟨post, exec, state, logs, out, err, unique⟩ :=
    void_relay ok fork (data_bound ready.shape.size) gas (retire_empty fork sel) run
  exact ⟨raw, post, ⟨run⟩, retired, checks, exec, state, logs, out, err, unique⟩

/-- `Catalog.succeeds` (`configure`) at the member's entry. -/
theorem catalog_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (sel : cdw x.s 0 / 2^224 = Config.selector) (ready : Catalog.Ready x.inner x.start)
    (gas : memberGas x.s x.b 3780000 0 ≤ x.b.gasLeft) :
    ∃ raw post, Nonempty (Exec 0 x.inner x.start (.ok raw)) ∧ Config.Authorized x.inner x.start ∧
      Config.Effect x.inner x.start raw ∧ Manager x.inner raw (Nat.toB256 (cdw x.inner 292)) ∧
      Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.state = raw.state ∧
      post.logs = x.b.logs ++ raw.logs ∧ post.output = [] ∧
      post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨-, fuel, -, -⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, authorized, effect, manager, -⟩ :=
    Catalog.succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value sel ready fuel
  obtain ⟨post, exec, state, logs, out, err, unique⟩ :=
    void_relay ok fork (data_bound ready.shape.size) gas (config_empty fork sel) run
  exact ⟨raw, post, ⟨run⟩, authorized, effect, manager, exec, state, logs, out, err, unique⟩

/-- `Update.succeeds` (`edit`) at the member's entry. -/
theorem update_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (sel : cdw x.s 0 / 2^224 = Edit.selector) (prepared : Update.Prepared x.inner x.start)
    (gas : memberGas x.s x.b 7500000 0 ≤ x.b.gasLeft) :
    ∃ raw post, Nonempty (Exec 0 x.inner x.start (.ok raw)) ∧ Edit.Survivor x.inner raw ∧
      Edit.Answer x.inner x.start ∧
      (if cdw x.inner 68 = 0 then (∃ o, Edit.Removed x.inner x.start o raw) ∧
        Edit.lookup x.inner raw 36 = blank ∧ cdw x.inner 324 ≠ cdw x.inner 36
        else ∃ o, Edit.Applied x.inner x.start o raw) ∧
      Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.state = raw.state ∧
      post.logs = x.b.logs ++ raw.logs ∧ post.output = [] ∧
      post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨-, fuel, -, -⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, survivor, answer, effect, -⟩ :=
    Update.succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value sel prepared fuel
  obtain ⟨post, exec, state, logs, out, err, unique⟩ :=
    void_relay ok fork (data_bound prepared.shape.size) gas (edit_empty fork sel) run
  exact ⟨raw, post, ⟨run⟩, survivor, answer, effect, exec, state, logs, out, err, unique⟩

/-- `Recover.succeeds` (`reset`) at the member's entry. -/
theorem recover_succeeds (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (sel : cdw x.s 0 / 2^224 = Reset.selector) (prepared : Recover.Prepared x.inner x.start)
    (gas : memberGas x.s x.b 7500000 0 ≤ x.b.gasLeft) :
    ∃ raw post, Nonempty (Exec 0 x.inner x.start (.ok raw)) ∧ Reset.Authorized x.inner x.start ∧
      Edit.factHash 3 (rowView x.inner x.start (cdw x.inner 4)).id ≠ 0 ∧
      Edit.factHash 4 (cdw x.inner 100) ≠ 0 ∧ Reset.Applied x.inner x.start raw ∧
      Reset.Effect x.inner x.start raw ∧ Manager x.inner raw (Nat.toB256 (cdw x.inner 68)) ∧
      Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.state = raw.state ∧
      post.logs = x.b.logs ++ raw.logs ∧ post.output = [] ∧
      post.error = none ∧ ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  obtain ⟨-, fuel, -, -⟩ := memberGas_funds ok gas
  obtain ⟨raw, ⟨run⟩, authorized, current, survivor, applied, effect, manager, -⟩ :=
    Recover.succeeds (s := x.inner) (b := x.start) rfl ⟨rfl, rfl⟩ fork value sel prepared fuel
  obtain ⟨post, exec, state, logs, out, err, unique⟩ :=
    void_relay ok fork (data_bound prepared.shape.size) gas (reset_empty fork sel) run
  exact ⟨raw, post, ⟨run⟩, authorized, current, survivor, applied, effect, manager, exec, state, logs, out,
    err, unique⟩

end Blanc.Lift.FlatSafeOwner.Live.Member
