import FlatV.ConfigFront
import FlatV.ConfigGate
import FlatV.ConfigHash
import FlatV.ConfigCopy

namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b d initial : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def targetId (s : Sevm) := profileHash (proposed s)

theorem beginConfig (fork : CoveredFork s.benvStat.fork) (init : b.getStor = initial.getStor)
    (space : Space M 100000) (hs : cdw s 4 < 2^128)
    (run : SFunc.Run prog s (St b (args s ++ tag :: S) M G) t_04fd_c85 (.returned d)) :
    Manager s initial (Nat.toB256 (cdw s 4)) ∧ words s initial (mapSlot (targetId s) 6) % 256 = 0 ∧
      cdw s 36 < 2^160 ∧ cdw s 100 < 2^160 ∧ cdw s 196 ≤ 1 ∧
      ∃ u m gas, u.getStor = initial.getStor ∧ u.logs = b.logs ∧ Space m 90000 ∧
        SFunc.RunCut prog s [] (St u (Nat.toB256 (targetId s) :: (args s ++ tag :: S)) m gas)
          t_0569_c85 (.done (.returned d)) := by
  have p := run.cut
  unfold args at p
  ow at p
  obtain ⟨after,Y,_,same,len,⟨_,check⟩,p⟩ := skip (k := 90) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  obtain ⟨manager,free⟩ := manager_check (n := 98848) hs space fork check
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 135) (by decide) rfl p
  obtain ⟨_,_,_,rfl,room,profile,bit⟩ := Config.copy (u := 98656) free a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 136) (by decide) rfl p
  obtain ⟨_,_,rfl,room⟩ := Config.hash (u := 98400) fork room profile a
  obtain ⟨live,u,m,g,st,logs,left,p⟩ := gate (id := targetId s) fork (room.weaken (by decide)) p
  have store : words s after = words s initial :=
    funext (sto_of_stor (congrFun (same.trans init)) s.currentTarget)
  rw [store] at live
  exact ⟨manager.transport init.symm,live,profile.adapterBound,profile.dependencyBound,bit,
    u,m,g,st.trans (same.trans init),
    logs.trans (silentCall (k := 90) (by decide) rfl check),left,p⟩

end Blanc.Lift.FlatSafeOwner.Config
