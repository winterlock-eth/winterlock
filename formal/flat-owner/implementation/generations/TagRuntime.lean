import FlatV.TagFuture

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {heads : Nat → Nat → Prop} {first : Reconcile.Plan}

/-- The remaining per-read reset obligations are names and addresses.
Old row and profile bounds and fresh head contents follow from history. -/
structure Reset.Layout (s : Sevm) (c : Codec) (r : Agile.Row) (v : Scheme) : Prop where
  named : Agile.ident v = cdw s 100 → v = .reusable (cdw s 100)
  row : r ≠ Reset.heir s → Reset.Untouched s (mapSlot (rowId r) 3 + 4)
  rest : r.group ≠ (Reset.heir s).group → ∀ i, i < 2 →
    Reset.Untouched s (headSlot (cdw s 36) r.group + i)
  admission : Agile.ident v ≠ cdw s 100 → Reset.Untouched s (c.slot (Agile.ident v) 5)
  tombstone : Reset.Untouched s (c.slot (Agile.ident v) 6)
  profileFlag : Agile.ident v = cdw s 100 → Reset.Untouched s (mapSlot (cdw s 100) 4 + 5)

theorem Reset.context_of_history (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = Reset.selector)
    (run : Exec 0 s b (.ok d)) (checks : Reset.Checks s b c m e reads)
    (sep : Reset.Separated s) (tags : Watched reads (words s b)) (unused : Future heads (words s b))
    (root : heads (cdw s 36) (Reset.heir s).group)
    (layout : ∀ r v, reads r v → heads (cdw s 36) r.group ∧ Reset.Layout s c r v) :
    Reset.Context s b c m e reads := by
  have auth := (Reset.reset image fresh fork sel run).1
  have later : era.read (words s b) < cdw s 36 := by
    change words s b 0 / 1 % 2^64 < _
    rw [Nat.div_one]
    exact auth.advance
  refine ⟨checks,sep,unused _ _ root later,?_⟩
  intro r v read
  obtain ⟨pair,a⟩ := layout r v read
  have h := tags r v read c checks.hash
  exact ⟨a.named,a.row,fun _ => h.row,a.rest,fun _ => unused _ _ pair later,
    a.admission,h.admission,a.tombstone,a.profileFlag⟩

structure Reach (s : Sevm) (b : Devm) (first : Reconcile.Plan)
    (reads : Agile.Row → Scheme → Prop) (heads : Nat → Nat → Prop) (c : Codec) (m : Agile.State) : Prop where
  signed : Signed.Tracked s b first reads c m
  tags : Watched reads (words s b)
  unused : Future heads (words s b)

open _root_.Blanc.Lift.Init.Member (Installed frame)

theorem Reach.initial {msg : Msg} {post : Devm} {p : Profile} {pk : Nat}
    (init : Installed msg post p pk reads)
    (dis : Init.Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Init.Frame (frame msg) p pk r v)
    (sep : Away heads 1 (Init.Outside (frame msg) p pk)) :
    Reach (frame msg) post (firstPlan (profileHash p) pk) reads heads (Init.codec (frame msg) p pk)
      (Agile.initial (firstPlan (profileHash p) pk)) :=
  ⟨Signed.initial init,Watched.initial init.stored dis init.reusable frames,Future.initial init.stored dis sep⟩

theorem Reach.advance (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s b (.ok d))
    (before : Reach s b first reads heads c m)
    (checks : All.Invariant (domain s) first reads (words s b) c m → Watched reads (words s b) →
      Future heads (words s b) → All.Conditions s b d c m e reads)
    (pins : Signed.Management s b) (sep : SeparateAdmission s reads) (layout : FutureLayout s b heads) :
    All.Result s b d c m e reads ∧ ∃ c' t, Reach s d first reads heads c' t := by
  have ctx := checks before.signed.invariant before.tags before.unused
  obtain ⟨result,tags,c',t,after⟩ := Watched.advance image fresh fork run before.signed before.tags
    (fun _ _ => ctx) pins sep
  exact ⟨result,c',t,after,tags,before.unused.post image fresh fork run ctx layout result⟩

end Blanc.Lift.FlatSafeOwner
