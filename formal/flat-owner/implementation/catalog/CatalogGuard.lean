import FlatV.CatalogGate
import FlatV.CatalogBeginCopy
import FlatV.LivePresence

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f id G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem guard {x : B256} (fork : CoveredFork s.benvStat.fork) (room : Room M f 100000)
    (lo : f ≤ M.size) (hi : M.size ≤ f+63) (al : M.size%32=0)
    (high : f ≤ 40000) (af : (f+28)%32=0) (ok : Change s b id) (onFlag : cdw s 228 ≠ 0)
    (stack : S.length ≤ 4) (gas : 18000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, u.state = b.state → m.size = f+192+28 →
      Room m (f+192) 1152 → G ≤ g+18000 →
      Reaches prog s (St u (Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_0605_c3 P) :
    Reaches prog s (St b (x :: Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_05b5_c85 P := by
  let args := Nat.toB256 id :: (Config.args s ++ tag :: S)
  have short : args.length ≤ 12 := by
    simp only [args,Config.args,List.length_append,List.length_cons,List.length_nil]; omega
  have sp : Room M f (192+1152) := ⟨room.wf,room.free,room.low,by omega⟩
  obtain ⟨m,g,cost,sz,rm,fields,read⟩ :=
    copy (G:=G-39) (b:=b) (tag:=Nat.toB256 1479) (S:=Nat.toB256 1484 :: args)
      fork sp lo hi al high af (by decide) ok.lower ok.limit ok.adapter ok.dep ok.bit
      (by wroom) (by omega)
  have avail := ok.enable onFlag
  obtain ⟨c,h,state,paid,check⟩ :=
    presence_if (G:=g-12) (tag:=Nat.toB256 1484) (S:=args) fork sz
      (by omega) (by omega) (by omega) fields avail.present avail.adapter avail.dep
      (by omega) (by omega)
  simp only [args,Config.args,List.cons_append,List.nil_append] at check read ⊢
  rw [show G = G-39+39 by omega]
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 7
  rw [endArg ok.limit]
  fby rx_callRet rfl read
  rw [show g = g-12+12 by omega]
  fwalk 2
  fby rx_callRet rfl check
  fpay 21
  fwalk 5
  fby rx_bs (by decide)
  exact tail _ _ _ state sz rm (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
