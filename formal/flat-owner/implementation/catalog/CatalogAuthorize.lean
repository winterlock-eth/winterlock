import FlatV.CatalogAuthorizeDigest
import FlatV.LiveApprove
import FlatV.LiveRow

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G id : Nat}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

/-- Look up a live manager, compute the configuration statement and
verify the submitted proof before either configuration branch can run. -/
theorem authorize (fork : CoveredFork s.benvStat.fork)
    (room : Room M 1408 1152) (size : M.size = 1408)
    (mgr : CanManage s b (cdw s 4)) (flag : cdw s 228 ≤ 1)
    (cap : (Edit.sliceLen s 260).toNat ≤ 32768)
    (accept : Approval s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
      0 (stored s b (cdw s 4)).height (Nat.toB256 (Config.configHash s (words s b) id))
      (Edit.slicePtr s 260) (Edit.sliceLen s 260))
    (stack : S.length ≤ 4) (gas : 3300000 ≤ G)
    (tail : ∀ c m g f, Preserves b c → G ≤ g+3200000 → Room m f 100000 →
      f ≤ m.size → m.size ≤ f+63 → m.size%32=0 → f ≤ 40000 → (f+28)%32=0 →
      Reaches prog s (St c (Nat.toB256 id :: (Config.args s ++ tag :: S)) m g) t_055f_c84 P) :
    Reaches prog s (St b (Nat.toB256 id :: (Config.args s ++ tag :: S)) M G) t_053f_c84 P := by
  let args := Nat.toB256 id :: (Config.args s ++ tag :: S)
  have short : args.length ≤ 12 := by simp only [args,Config.args,List.length_cons,List.length_append,List.length_nil]; omega
  obtain ⟨u,N,h,paid,same,sz,frame,_,lookup⟩ :=
    row_lookup (pad:=0) (n:=192) (b:=b) (G:=G-21) (tag:=Nat.toB256 1355)
      (S:=Nat.toB256 1375 :: args) fork room mgr.width mgr.era mgr.epoch
      (by omega) (by omega) (by decide) (by omega) (by decide) (by decide) (by wroom) (by omega)
  have space : Room N 2048 1536 := ⟨frame.room.wf,frame.room.free,by decide,by decide⟩
  obtain ⟨v,T,k,spent,state,final,wf,fp,keep,hash⟩ :=
    digest (G:=h-27) (id:=id) (tag:=Nat.toB256 1367)
      (S:=Nat.toB256 1856 :: Nat.toB256 1375 :: args)
      fork space (by omega) mgr same flag (by wroom) (by omega)
  obtain ⟨_,⟨c,m,g,f,pr,charged,r,_,align,inside,al,limit,extra,rfl⟩,approved⟩ :=
    approve (G:=k-20) (k:=1856) (f:=3136) (idx:=0) (tag:=Nat.toB256 1375) (S:=args)
      fork state (by decide) (by omega) (by decide) (by decide) (by omega) (by omega) (by omega)
      wf fp ((keep 1856 (by decide) (by decide)).trans frame.id)
      ((keep 1888 (by decide) (by decide)).trans frame.material)
      ((keep 1984 (by decide) (by decide)).trans frame.height)
      mgr.enabled accept cap (by decide) (Nat.mod_lt _ (by decide : 0 < 256)) (by omega) (by omega)
  have push := fork.rules_push0
  rw [show G = G-21+21 by omega]
  simp only [Config.args,List.cons_append,List.nil_append]
  fwalk 5
  fby rx_callRet rfl lookup
  rw [show h = h-27+27 by omega]
  fwalk 1
  fby rx_mloadN (i' := 1728) (n := 2048) (v := Nat.toB256 1856)
    rfl (by omega) (by decide) (by decide) frame.ptr (by wroom)
  fwalk 5
  fby rx_callRet rfl hash
  rw [show k = k-20+20 by omega]
  fwalk 5
  fby rx_callRet rfl approved
  exact tail c m g f pr (by omega) r inside extra al (by omega) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Catalog
