import FlatV.InitMember
import FlatV.AllInvariant

/-! The created member starts the runtime refinement: creation's codec with edit's
group history codec represents the initial book, which `FlatSafeOwner.All.advance` carries across
successful calls. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {msg : Msg} {post : Devm} {pk : Nat} {reads : Agile.Row → Scheme → Prop}

/-- The group heads of creation's codec, as the runtime proofs read them: edit's
history codec (an empty group's head is 0, so the bootstrap premise `blank` holds). -/
theorem codec_head (s : Sevm) (pk : Nat) : (codec s pk FlatSafeOwner.Edit.historyHead).head = FlatSafeOwner.Edit.historyHead := rfl

/-- The refinement invariant `All.Invariant` at the new member: its storage represents
the initial book of the genesis plan under creation's codec (heads by `FlatSafeOwner.Edit.historyHead`)
for every query apart from slot 0, the history is the empty run and every live key height
is bounded. -/
theorem Installed.initial (h : Installed msg post pk)
    (started : (frame msg).benvStat.time.toNat % 2^64 ≠ 0) (away : ∀ r q, reads r q → Away r q)
    (named : ∀ r q, reads r q → Agile.ident q = genesisId → q = .reusable genesisId) :
    FlatSafeOwner.All.Invariant (FlatSafeOwner.domain (frame msg)) (firstPlan genesisId (keyOf pk)) reads
      (sto post msg.currentTarget) (codec (frame msg) pk FlatSafeOwner.Edit.historyHead)
      (Agile.initial (firstPlan genesisId (keyOf pk))) :=
  ⟨h.bootstrap started (fun g => FlatSafeOwner.Edit.historyHead_empty g 0) away named,.refl _,FlatSafeOwner.All.Bounded.initial _⟩

end Blanc.Lift.Init.Member
