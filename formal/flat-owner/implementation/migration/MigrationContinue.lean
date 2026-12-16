import FlatV.MigrationMember

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatProxy MemberCall
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {x : MemberCall} {s : Sevm} {d : Devm} {z : Nat} {r : RowData} {p : Profile}

/-- Sufficient gas measured at proxy entry, including the calldata copy,
access to the implementation and EIP-150 withholding. -/
theorem MemberCall.funded {fuel sel : Nat} (ok : x.Ready)
    (fork : CoveredFork x.s.benvStat.fork) (value : x.s.value = 0)
    (selector : cdw x.s 0 / 2^224 = sel) (write : x.s.isStatic = false)
    (limit : x.s.data.length < 2^64)
    (gas : beforeCost x.s + access x.b + fuel + fuel / 63 ≤ x.b.gasLeft) :
    Entry x.inner x.start sel fuel := by
  refine ⟨rfl,⟨rfl,rfl⟩,fork,value,selector,?_,write,limit⟩
  change fuel ≤ stipend x.b x.gas
  unfold stipend except64th
  rw [ok.gasLeft] at gas
  omega

/-- The survivor returned to the caller can sign a further admissible
configuration through the member, with its own fresh signed calldata. -/
theorem member_again (manager : Holds s d z r p) (next : Continues s d x.s x.b)
    (ok : x.Ready) (args : Change x.inner x.start z r) (present : PresentFor x.start r.id p)
    (clear : words x.s x.b (mapSlot (Config.targetId x.inner) 5) / 2^64 % 256 = 0)
    (fresh : cdw x.inner 228 ≠ 0 → ¬ admittedFlag (words x.s x.b) (Config.targetId x.inner))
    (available : cdw x.inner 228 ≠ 0 → PresentFor x.start (Config.targetId x.inner) (Config.proposed x.inner))
    (dependency : cdw x.inner 228 ≠ 0 → builtinCode (Config.targetId x.inner) ≠ 0 →
      (x.start.getCode (Nat.toB256 (Config.proposed x.inner).dependency).toAdr).toList ≠ []) :
    ∃ raw post, x.Delivered raw post ∧ Holds x.s post z r p := by
  obtain ⟨raw, done, after⟩ :=
    again (manager.resume next) x.enter args present (by rw [x.enter.storage]; exact clear)
      (by rw [x.enter.storage]; exact fresh) available dependency
  obtain ⟨post, h⟩ := deliver ok args.call (by decide) (config_void args.call) done
  exact ⟨raw, post, h, after.resume h.exit⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
