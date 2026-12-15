import FlatV.CatalogBeginCopy
import FlatV.CatalogBeginHash
import FlatV.LiveManager

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Check manager authority before copying and hashing the requested profile.
    A clear tombstone allows both the registration and retirement cases. -/
theorem begin (fork : CoveredFork s.benvStat.fork) (size : M.size = 96) (room : Room M 128 1152)
    (mgr : CanManage s b (cdw s 4)) (lower : 228 ≤ s.data.length) (limit : s.data.length < 2^64)
    (adapter : cdw s 36 < 2^160) (dep : cdw s 100 < 2^160) (bit : cdw s 196 ≤ 1)
    (live : words s b (mapSlot (Config.targetId s) 6)%256=0)
    (stack : S.length ≤ 4) (gas : 115000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) (g : Nat), u.state = b.state → G ≤ g+115000 →
      m.size = 1408 → Room m 1408 1152 →
      Reaches prog s (St u (Nat.toB256 (Config.targetId s) :: (Config.args s ++ tag :: S)) m g)
        t_0569_c85 P) :
    Reaches prog s (St b (Config.args s ++ tag :: S) M G) t_04fd_c85 P := by
  let args := Config.args s ++ tag :: S
  have short : args.length ≤ 11 := by simp only [args,Config.args,List.length_append,List.length_cons,List.length_nil]; omega
  obtain ⟨c,m,g,paid,st,sz,rm,_,check⟩ := manager (δ := 0) (n := 0) (G := G-18)
    (tag := Nat.toB256 1286) (S := args) fork room (by omega) (by omega) (by decide)
    (by omega) (by omega) (by decide) (by decide) mgr (by omega) (by omega)
  have alloc : Room m 960 (192+(256+1152)) := ⟨rm.wf,rm.free,by decide,by decide⟩
  have sz0 : m.size = 960 := by omega
  obtain ⟨n,h,spent,sn,rn,fields,read⟩ := copy (pad := 0) (b := c) (G := g-40)
    (tag := Nat.toB256 1305) (S := Nat.toB256 1310 :: Nat.toB256 0 :: args)
    fork alloc (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    lower limit adapter dep bit (by wroom) (by omega)
  obtain ⟨t,j,cost,ts,tr,digest⟩ := hash (b := c) (G := h-12)
    (tag := Nat.toB256 1310) (S := Nat.toB256 0 :: args)
    fork rn sn fields (by wroom) (by omega)
  have push := fork.rules_push0
  simp only [args,Config.args,List.cons_append,List.nil_append] at check read digest ⊢
  rw [show G = G-18+18 by omega]
  fwalk 4
  fby rx_callRet rfl check
  rw [show g = g-40+40 by omega]
  fwalk 4
  fby rx_calldatasize (by wroom)
  fwalk 7
  rw [endArg limit]
  fby rx_callRet rfl read
  rw [show h = h-12+12 by omega]
  fwalk 2
  fby rx_callRet rfl digest
  have lo : 96 ≤ t.size := by omega
  have al : t.size%32=0 := by omega
  fpay 100
  fwalk 4
  scratch0 al, lo
  fwalk 2
  scratch32 al, lo
  fwalk 2
  scratchK al, lo, (Config.targetId s), 6
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 60
  fwalk 7
  have eq : words s c = words s b := funext (sto_of_stor (congrFun (fromState st)) s.currentTarget)
  rw [←eq] at live
  unfold words at live
  fby rx_bs (by onorm; rw [Nat.and_comm, and_8]; omega)
  obtain ⟨sf,rf,_⟩ := scratchFrame (u := Nat.toB256 (Config.targetId s)) (v := Nat.toB256 6) tr lo
  exact tail _ _ _ ((loadedState _ c _).trans st) (by omega) (sf.trans ts) rf

end Blanc.Lift.FlatSafeOwner.Live.Catalog
