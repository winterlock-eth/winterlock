import FlatV.MigrationState

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s t : Sevm} {b c d : Devm} {z id : Nat} {r : RowData} {p : Profile}

/-- A fresh, adequately funded implementation call. -/
structure Entry (s : Sevm) (b : Devm) (sel gas : Nat) : Prop where
  image : s.code = code
  fresh : Exec.FreshEntry s b
  fork : CoveredFork s.benvStat.fork
  value : s.value = 0
  selector : cdw s 0 / 2^224 = sel
  budget : gas ≤ b.gasLeft
  write : s.isStatic = false
  limit : s.data.length < 2^64

def Success (s : Sevm) (b d : Devm) :=
  Nonempty (Exec 0 s b (.ok d)) ∧ ∀ out, Exec 0 s b out → out = .ok d

/-- Both configuration calls name the same row as issuer and survivor. The
words the manager check reads are apart from the words the call writes, and the
signature method of the row's key supplies the walk of `_verify` on the signed
digest (`VerifyWalk`, for example `Catalog.ApprovalLsf.walk` or `VerifyWalk.original`). -/
structure Change (s : Sevm) (b : Devm) (z : Nat) (r : RowData) : Prop where
  call : Entry s b Config.selector 3780000
  signer : cdw s 4 = z
  hint : cdw s 292 = z
  shape : Catalog.ConfigShape s
  deadline : s.benvStat.time.toNat ≤ Config.configDeadline s
  genesis : GenesisHashes s b
  apart : ManagerReads s b z (Catalog.Kept (Config.targetId s))
  signed : VerifyWalk s b r.id r.material r.height (Catalog.signedDigest s b) 0
    (Config.configPtr s) (Config.configLen s)

/-- The profile an enabled key reads: a built-in one from code, a configured one
as submitted. -/
def enabledProfile (s : Sevm) : Profile :=
  if builtinCode (Config.targetId s) = 0 then Config.proposed s
  else builtinProfile (builtinCode (Config.targetId s))

theorem Change.execute (args : Change s b z r) (manager : Holds s b z r p)
    (present : PresentFor b r.id p)
    (clear : words s b (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0)
    (fresh : cdw s 228 ≠ 0 → ¬ admittedFlag (words s b) (Config.targetId s))
    (available : cdw s 228 ≠ 0 → PresentFor b (Config.targetId s) (Config.proposed s))
    (dependency : cdw s 228 ≠ 0 → builtinCode (Config.targetId s) ≠ 0 →
      (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ []) :
    ∃ d, Success s b d ∧ Holds s d z r p := by
  have entry := args.call
  have mgr := manager.usable present
  have ready : Catalog.Ready s b := by
    refine ⟨entry.write, args.shape, args.deadline, ?_, ?_, ?_, args.genesis, clear, ?_, fresh, available,
      dependency⟩
    · rw [args.signer]; exact mgr
    · rw [args.hint]; exact mgr
    · rw [args.hint]; exact args.apart
    · rw [args.signer, manager.live]; exact args.signed
  obtain ⟨post, ⟨run⟩, _, _, _, unique⟩ := Catalog.succeeds entry.image entry.fresh entry.fork
    entry.value entry.selector ready entry.budget
  obtain ⟨_, effect, code, _, _⟩ := Config.configure_logged entry.image entry.fresh entry.fork entry.selector run
  refine ⟨post, ⟨⟨run⟩, unique⟩, manager.keep args.apart ?_ code⟩
  intro j kept
  unfold Config.Effect at effect
  split at effect
  · rw [effect]; exact Catalog.wrRetire_kept kept
  · rw [effect.write]; exact Catalog.wrEnable_kept kept

/-- Enabling a key that is not admitted in this era: the row keeps managing, and
the key is admitted with its profile. -/
theorem enable (args : Change s b z r) (manager : Holds s b z r p)
    (present : PresentFor b r.id p) (on : cdw s 228 = 1)
    (clear : words s b (mapSlot (Config.targetId s) 5) / 2^64 % 256 = 0)
    (sep : Config.Separated (Config.targetId s))
    (fresh : ¬ admittedFlag (words s b) (Config.targetId s))
    (available : PresentFor b (Config.targetId s) (Config.proposed s))
    (dependency : builtinCode (Config.targetId s) ≠ 0 →
      (b.getCode (Nat.toB256 (Config.proposed s).dependency).toAdr).toList ≠ []) :
    ∃ d, Success s b d ∧ Holds s d z r p ∧ Admitted s d (Config.targetId s) (enabledProfile s) := by
  obtain ⟨post, success, after⟩ := args.execute manager present clear (fun _ => fresh)
    (fun _ => available) (fun _ => dependency)
  have h := args.call
  obtain ⟨_, enabled, gate, _⟩ :=
    Config.admission h.image h.fresh h.fork h.selector success.1.some on sep
  refine ⟨post, success, after, gate, ?_⟩
  have e := enabled.profile
  unfold enabledProfile
  exact e

/-- Retiring a key: the row keeps managing, and the key's retirement byte is set. -/
theorem retire (args : Change s b z r) (manager : Holds s b z r p)
    (present : PresentFor b r.id p) (off : cdw s 228 = 0) (target : Config.targetId s = id)
    (clear : words s b (mapSlot id 5) / 2^64 % 256 = 0) :
    ∃ d, Success s b d ∧ Holds s d z r p ∧ words s d (mapSlot id 5) / 2^64 % 256 = 1 := by
  obtain ⟨post, success, after⟩ := args.execute manager present (by rw [target]; exact clear)
    (fun h => False.elim (h off)) (fun h => False.elim (h off)) (fun h => False.elim (h off))
  have h := args.call
  rw [← target]
  exact ⟨post, success, after,
    (Config.retirement h.image h.fresh h.fork h.selector success.1.some off).1⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
