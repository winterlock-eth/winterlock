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

/-- Both configuration calls name the same row as issuer and survivor.
The key used by the approval is supplied by the preceding state. -/
structure Change (s : Sevm) (b : Devm) (z : Nat) (r : RowData) : Prop where
  call : Entry s b Config.selector 3700000
  signer : cdw s 4 = z
  hint : cdw s 292 = z
  adapter : cdw s 36 < 2^160
  dep : cdw s 100 < 2^160
  bit : cdw s 196 ≤ 1
  offset : cdw s 260 = 320
  fits : 356 + cdw s 324 ≤ s.data.length
  cap : (Edit.sliceLen s 260).toNat ≤ 32768
  apart : ManagerReads s b z (Catalog.Outside s (Config.targetId s))
  signed : Approval s b r.id r.material 0 r.height
    (Nat.toB256 (Config.configHash s (words s b) (Config.targetId s)))
    (Edit.slicePtr s 260) (Edit.sliceLen s 260)

theorem Change.execute (args : Change s b z r) (manager : Holds s b z r p)
    (present : Present b p) (bit : cdw s 228 ≤ 1)
    (clear : words s b (mapSlot (Config.targetId s) 6) % 256 = 0)
    (separate : cdw s 228 ≠ 0 → Config.Separated (Config.targetId s))
    (enable : cdw s 228 ≠ 0 → Catalog.Available s b (Config.targetId s)) :
    ∃ d, Success s b d ∧ Holds s d z r p := by
  have entry := args.call
  have mgr := manager.usable present
  have low : 228 ≤ s.data.length := by have := args.fits; omega
  have ready : Catalog.Ready s b := by
    refine ⟨⟨entry.write,low,entry.limit,args.adapter,args.dep,args.bit,enable,?_,?_⟩,
      ?_,clear,bit,args.cap,?_⟩
    · rw [args.hint]; exact mgr
    · rw [args.hint]; exact args.apart
    · rw [args.signer]; exact mgr
    · rw [args.signer,manager.current.2]; exact args.signed
  obtain ⟨post,⟨run⟩,_,_,_,unique⟩ := Catalog.succeeds entry.image entry.fresh entry.fork
    entry.value entry.selector args.offset args.fits ready entry.budget
  refine ⟨post,⟨⟨run⟩,unique⟩,manager.keep args.apart ?_⟩
  intro j away
  by_cases off : cdw s 228 = 0
  · have other := (Config.retirement entry.image entry.fresh entry.fork entry.selector run off).2.2
    exact other j (by simpa only [Catalog.Outside,ite_eq_left off] using away)
  have on : cdw s 228 = 1 := by omega
  have result := Config.admission entry.image entry.fresh entry.fork entry.selector run on
    (separate off)
  exact result.2.1.other j (by simpa only [Catalog.Outside,Config.Outside,Config.OutsideProfile,ite_eq_right off] using away)

theorem enable (args : Change s b z r) (manager : Holds s b z r p)
    (present : Present b p) (on : cdw s 228 = 1)
    (clear : words s b (mapSlot (Config.targetId s) 6) % 256 = 0)
    (sep : Config.Separated (Config.targetId s))
    (available : Catalog.Available s b (Config.targetId s)) :
    ∃ d, Success s b d ∧ Holds s d z r p ∧
      Admitted s d (Config.targetId s) (Config.proposed s) := by
  obtain ⟨post,success,after⟩ := args.execute manager present (by omega) clear
    (fun _ => sep) (fun _ => available)
  have h := args.call
  obtain ⟨_,enabled,gate,_⟩ :=
    Config.admission h.image h.fresh h.fork h.selector success.1.some on sep
  exact ⟨post,success,after,gate,enabled.profile⟩

theorem retire (args : Change s b z r) (manager : Holds s b z r p)
    (present : Present b p) (off : cdw s 228 = 0) (target : Config.targetId s = id)
    (clear : words s b (mapSlot id 6) % 256 = 0) :
    ∃ d, Success s b d ∧ Holds s d z r p ∧ words s d (mapSlot id 6) % 256 = 1 := by
  obtain ⟨post,success,after⟩ := args.execute manager present (by omega)
    (by rw [target]; exact clear) (fun h => False.elim (h off)) (fun h => False.elim (h off))
  have h := args.call
  rw [← target]
  exact ⟨post,success,after,
    (Config.retirement h.image h.fresh h.fork h.selector success.1.some off).1⟩

end Blanc.Lift.FlatSafeOwner.Live.Migration
