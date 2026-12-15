import FlatV.ResetVerify
import FlatV.ResetRoot

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G i : Nat} {tag : B256} {S : List B256}

def Released (s : Sevm) (b : Devm) :=
  Config.Approved s b (issuerKey s b) (resetHash s (words s b) 0) 164

def Consented (s : Sevm) (b : Devm) :=
  Config.Approved s b (rootKey s) (resetHash s (words s b) 1) 196

theorem release (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (hs : cdw s 4 < 2^128) (loaded : Loaded s initial M i)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) M G)
      t_0b53_c11 (.done (.returned d))) :
    Released s initial ∧
    ∃ u gas g, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Room u.memory g 150000 ∧ IssuerAt s initial u.memory i g ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 i :: (args s ++ tag :: S)) u.memory gas)
        t_0b6c_c11 (.done (.returned d)) := by
  obtain ⟨f,⟨wf,fp,lo,hi⟩,issuer,key⟩ := loaded
  have bound := issuer.high
  have ptr := issuer.ptr
  unfold mword at ptr
  unfold args at p
  ow at p
  onorm at p
  rw [ptr] at p
  have left : Room (M.read i 32).2 f (budget 150000) :=
    ⟨by mem_disch,fp,lo,by unfold budget abiSpace; omega⟩
  have kept : Keeps M (M.read i 32).2 f := fun _ _ _ => rfl
  obtain ⟨_,_,_,st,logs,space,src,frame,p⟩ := prepare (role := 0) (n := 150000) fork init hs (by decide)
    left (issuer.move kept le_rfl) (key.transport kept bound) bound p
  ow at p
  onorm at p
  obtain ⟨yes,u,gas,g,same,endLogs,rest⟩ := verify (role := 0) (field := 164) fork st space src frame p
  exact ⟨yes,u,gas,g,same,endLogs.trans logs,rest⟩

end Blanc.Lift.FlatSafeOwner.Reset
