import FlatV.CatalogGuard
import FlatV.CatalogFinishRetire
import FlatV.CatalogWrite

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256}
    {S : List B256}

theorem unchanged {u : Devm} (st : u.state = b.state) : Preserves b u :=
  Preserves.before (u:=u) ⟨fun _ => rfl,fun _ _ => rfl⟩ st

/-- Either write leaves the named surviving manager usable, so the final
check and event can execute with the remaining gas. -/
theorem applyChange (fork : CoveredFork s.benvStat.fork) (room : Room M f 100000)
    (lo : f ≤ M.size) (hi : M.size ≤ f+63) (al : M.size%32=0)
    (high : f ≤ 40000) (af : (f+28)%32=0) (ok : Change s b id) (flag : cdw s 228 ≤ 1)
    (stack : S.length ≤ 4) (gas : 340000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_055f_c84
      (CommitDone S G 340000) := by
  simp only [Config.args,List.cons_append,List.nil_append]
  fpay 20
  fwalk 4
  by_cases off : cdw s 228 = 0
  · fby rx_bs (by rw [off]; decide)
    have sp : Room M f 1152 := ⟨room.wf,room.free,room.low,by omega⟩
    refine retire (tag:=tag) (S:=S) (id:=id) fork ok.write sp lo al stack (by omega) ?_
    intro u m g keep code space size paid
    have mgr := ok.manager.of_frame ok.sep (c:=u)
      (fun j safe => keep j (by simpa only [Outside,ite_eq_left off] using safe)) code
    obtain ⟨v,N,h,cost,run⟩ := finish (tag:=tag) (S:=S) (id:=id) (G:=g)
      fork ok.write space (by omega) (by omega) (by omega) (by omega) af mgr stack (by omega)
    exact ⟨_,⟨v,N,h,by omega,rfl⟩,run⟩
  fby rx_bz (by rw [show cdw s 228 = 1 by omega]; decide)
  refine fresh (tag:=tag) (S:=S) fork room lo al (ok.enable off) stack (by omega) ?_
  intro c m g x st size space paid
  refine guard fork space (by omega) (by omega) (by omega) high af
    (ok.preserved (unchanged st)) off stack (by omega) ?_
  intro d n h same sz sp cost
  refine enableWrite fork ok.write sp (by omega) (by omega) ok.adapter ok.dep ok.bit stack
    (by omega) ?_
  intro u t j keep code mem ts spent
  have before := ok.preserved (unchanged (same.trans st))
  have mgr := before.manager.of_frame before.sep (c:=u) (fun i safe => by
    simp only [Outside,ite_eq_right off] at safe
    exact keep i safe.1 safe.2) code
  obtain ⟨v,N,k,price,run⟩ := finish (tag:=tag) (S:=S) (id:=id) (G:=j)
    fork ok.write mem (by omega) (by omega) (by omega) (by omega) (by omega) mgr stack (by omega)
  exact ⟨_,⟨v,N,k,by omega,rfl⟩,run⟩

end Blanc.Lift.FlatSafeOwner.Live.Catalog
