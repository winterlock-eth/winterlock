import FlatV.ResetRelease

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1900000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G i f : Nat} {tag : B256} {S : List B256}

theorem accept (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (hs : cdw s 4 < 2^128) (space : Room b.memory f 150000) (issuer : IssuerAt s initial b.memory i f)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 i :: (args s ++ tag :: S)) b.memory G)
      t_0b6c_c11 (.done (.returned d))) :
    Consented s initial ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 ∧
    ∃ u gas g, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Room u.memory g 110000 ∧ IssuerAt s initial u.memory i g ∧
      SFunc.RunCut prog s [] (St u (Nat.toB256 i :: (args s ++ tag :: S)) u.memory gas)
        t_0bfe_c93 (.done (.returned d)) := by
  unfold args at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 92) (by decide) rfl p
  obtain ⟨_,_,rfl,room,plan,keep,he,hr⟩ := copy (u := 149872) space a
  obtain ⟨_,_,⟨wf,fp,lo,hi⟩,kept,rootKey,p⟩ := root (u := 149488) plan room le_rfl p
  have src := (issuer.move keep (Nat.le_add_right f 128)).move kept (Nat.le_add_right (f+128) 384)
  ow at p
  onorm at p
  obtain ⟨_,_,_,st,logs,left,old,frame,p⟩ := prepare (role := 1) (n := 110000) fork init hs (by decide)
    ⟨wf,fp,lo,by unfold budget abiSpace; omega⟩ src rootKey.key (by omega) p
  ow at p
  onorm at p
  obtain ⟨yes,u,gas,g,same,endLogs,rest⟩ := verify (role := 1) (field := 196) fork st left old frame p
  exact ⟨yes,he,hr,u,gas,g,same,endLogs.trans logs,rest⟩

end Blanc.Lift.FlatSafeOwner.Reset
