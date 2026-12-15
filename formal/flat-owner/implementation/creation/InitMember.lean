import FlatV.AllInvariant
import FlatV.InitProof
import FlatV.InitOpening
import FlatV.EditJournal

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy FlatSafeOwner
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct Frame Writes stamp codec)
open OwnerEvm.Proxy (Runs)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {msg : Msg} {raw post : Devm} {pk : Nat} {p : Profile}
  {reads : Agile.Row → Scheme → Prop}

/-- Postcondition for a new member, including the complete storage image,
the installed descriptor and the invariant used by the runtime proof. -/
structure Installed (msg : Msg) (post : Devm) (p : Profile) (pk : Nat)
    (reads : Agile.Row → Scheme → Prop) : Prop where
  clean : post.error = none
  runtime : post.getCode msg.currentTarget = FlatProxy.runtime
  reusable : p.oneTime = false
  material : pk ≠ 0
  checked : ProfileMatches (entry msg) p
  registered : evmProfile (frame msg) post (profileHash p) = p
  root : stamp (frame msg) p pk ≠ 0
  dated : words (frame msg) post (FlatSafeOwner.mapSlot 0 7) = FlatSafeOwner.Init.historyRoot (frame msg) p pk ∧
    FlatSafeOwner.Init.historyRoot (frame msg) p pk ≠ 0
  logs : post.logs = bootstrapLogs (frame msg) p pk
  stored : Writes (frame msg) post p pk
  initial : All.Invariant (domain (frame msg)) (firstPlan (profileHash p) pk) reads
    (words (frame msg) post) (codec (frame msg) p pk) (Agile.initial (firstPlan (profileHash p) pk))

/-- The nonzero stamp committed by both installation events is the
one reconstructed from the genesis link at the selected plan and head. -/
theorem Installed.replay_logs (h : Installed msg post p pk reads)
    {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk))
    (head : (heads (bootstrapLink (frame msg) p pk).child).val = FlatSafeOwner.Init.digest p pk) :
    let l := bootstrapLink (frame msg) p pk
    let value := (Stamp.replay (Edit.mix (frame msg) plans) heads [l] (some l.child)).val
    post.logs = firstAdmission (frame msg) p pk ++ registrationAt (frame msg) p pk value ∧
      value ≠ 0 := by
  dsimp only
  rw [genesis_replay plan head]
  exact ⟨h.logs,h.root⟩

/-- The selected journal starts in agreement with every live row. -/
theorem Installed.journal (h : Installed msg post p pk reads)
    {plans : Nat → Nat} {heads : Stamp.Heads}
    (plan : plans 1 = FlatSafeOwner.Init.planWord (firstPlan (profileHash p) pk))
    (head : (heads (bootstrapLink (frame msg) p pk).child).val = FlatSafeOwner.Init.digest p pk) :
    let first := firstPlan (profileHash p) pk
    let j := [bootstrapLink (frame msg) p pk]
    External.History (domain (frame msg)) first (Agile.initial first) j ∧
      Edit.Linked (frame msg) (codec (frame msg) p pk) (Agile.initial first) plans heads j := by
  refine ⟨.start,?_⟩
  intro r a g live
  rw [initial_row] at live
  split at live
  · rename_i same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj live)
    obtain ⟨group,id⟩ := same
    refine ⟨h.root,?_⟩
    simp only [Edit.refAt,External.name,group,id]
    exact genesis_replay plan head
  contradiction

theorem install (image : msg.code = creation (args p pk)) (bounds : Bounds p pk)
    (create : msg.codeAddress = none) (fork : CoveredFork msg.benv.stat.fork)
    (zero : msg.value = 0) (dis : Distinct (frame msg) p pk)
    (frames : ∀ r v, reads r v → Frame (frame msg) p pk r v)
    (run : Runs 0 (frame msg) (entry msg) (.ok raw)) (clean : raw.error = none)
    (enough : raw.output = FlatProxy.runtime.toList → 9000 ≤ raw.gasLeft) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post p pk reads ∧
      post.gasLeft = raw.gasLeft - 9000 := by
  obtain ⟨reuse,nz,matched,ad,dep,written,root,dated,out,logs⟩ :=
    constructor_frame image bounds fork dis run
  obtain ⟨post,exec,err,code,same,gas,keep⟩ :=
    FlatSafeOwner.Init.deposit msg raw create fork zero run clean out (enough out)
  have final : Writes (frame msg) post p pk := fun j =>
    (sto_of_stor (congrFun same) (frame msg).currentTarget j).trans (written j)
  exact ⟨post,exec,⟨err,code,reuse,nz,matched,FlatSafeOwner.Init.stored_profile final dis ad dep,
    root,⟨final.read dis 0 rfl,dated⟩,keep.trans logs,final,FlatSafeOwner.Init.bootstrap final dis reuse frames,.refl _,All.Bounded.initial _⟩,gas⟩

end Blanc.Lift.Init.Member
