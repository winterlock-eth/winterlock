import FlatV.VoteSplitWords
import FlatV.LiveMemory
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def Finished (limit free : Nat) (o : Outcome) :=
  ∃ d, o = .returned d ∧ limit ≤ d.gasLeft+20000 ∧ d.gasLeft ≤ limit ∧ d.memory.size%32=0 ∧
    free ≤ d.memory.size ∧ d.memory.size ≤ free+63

theorem digestReturn {message : Bool} (hp : Sign.pos s < 2^65) (hs : Sign.size s < 2^64)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128)
    (walk : Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) ::
      Nat.toB256 (if message then 1 else 0) :: Nat.toB256 (Sign.account s) :: tag :: S) M G)
      t_2436_c146 (Finished G (if message then 450 else 738))) :
    let free := if message then 450 else 738
    ∃ (m : Mem) (gas : Nat), G ≤ gas+20000 ∧ gas ≤ G ∧ Room m free 100000 ∧ m.size%32=0 ∧ free ≤ m.size ∧
      m.size ≤ free+63 ∧ SFunc.RunExact prog s (St b (Nat.toB256 (Sign.size s) ::
        Nat.toB256 (Sign.pos s) :: Nat.toB256 (if message then 1 else 0) ::
        Nat.toB256 (Sign.account s) :: tag :: S) M G) t_2436_c146
        (.returned (St b (Nat.toB256 (Sign.envelopeHash s message) :: S) m gas)) := by
  obtain ⟨_,⟨d,rfl,cost,spent,al,low,hi⟩,run⟩ := walk
  obtain ⟨m,g,rfl,space⟩ := Sign.digest ⟨wf,fp,by decide,by decide⟩ hp hs (Blanc.Lift.Init.Member.erase_exact run)
  refine ⟨m,g,cost,spent,⟨space.wf,space.free,space.low,?_⟩,al,low,hi,run⟩
  have := space.high
  omega

end Blanc.Lift.FlatSafeOwner.Live.Vote
