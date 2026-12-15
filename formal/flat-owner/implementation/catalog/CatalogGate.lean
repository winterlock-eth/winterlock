import FlatV.CatalogPolicy
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem fresh (fork : CoveredFork s.benvStat.fork) (room : Room M f 100000)
    (lo : f ≤ M.size) (al : M.size%32=0) (avail : Available s b id)
    (stack : S.length ≤ 4) (gas : 5000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g x, u.state = b.state → m.size = M.size →
      Room m f 100000 → G ≤ g+5000 →
      Reaches prog s (St u (x :: Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_058b_c84 P) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_0566_c84 P := by
  have push := fork.rules_push0
  have low := room.low
  have enough : 96 ≤ M.size := by omega
  simp only [Config.args,List.cons_append,List.nil_append]
  fpay 10
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 2
  scratch0 al, enough
  fwalk 2
  scratch32 al, enough
  fwalk 3
  scratchK al, enough, id, 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 60
  fwalk 9
  fby rx_btz (by onorm; rw [Nat.and_comm, and_64]; have h := avail.fresh; unfold words at h; omega)
  obtain ⟨sz,mem,_⟩ := scratchFrame (u:=Nat.toB256 id) (v:=Nat.toB256 5) room enough
  exact tail _ _ _ _ (by simp only [loadedState]) sz mem (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
