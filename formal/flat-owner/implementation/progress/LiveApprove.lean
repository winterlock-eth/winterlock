import FlatV.LiveAnswer
import FlatV.LivePrepare
import FlatV.LiveArgs
import FlatV.LiveFront

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b u : Devm} {M : Mem} {G : Nat}
    {tag : B256} {S : List B256}

/-- The only assumption about how the verifier answers. The bytes are
fixed by the caller's calldata and the pre-state, including the group epoch. -/
def ApprovesRetirement (s : Sevm) (b : Devm) :=
  let r := stored s b (cdw s 4)
  let p := evmProfile s b r.id
  Accepts s b (Nat.toB256 p.adapter).toAdr
    (adapterInputAt p r.material (retireWord s b).toNat 0 r.height
      (s.data.sliceD (proofPtr s).toNat (proofLen s).toNat 0))

def Verified (b : Devm) (G : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (v c : Devm) (m : Mem) (g f : Nat), v.state = b.state ∧ Preserves v c ∧
    G ≤ g+3070000 ∧ Room m f 1152 ∧ 3172 ≤ f ∧ (f+28)%32=0 ∧
    f ≤ m.size ∧ m.size%32=0 ∧ m.size ≤ 37000 ∧ o = .returned (St c S m g)

theorem approve (fork : CoveredFork s.benvStat.fork) (st : u.state = b.state)
    (size : M.size = 2688) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2688)
    (id : mword M 1408 = Nat.toB256 (stored s b (cdw s 4)).id)
    (key : mword M 1440 = Nat.toB256 (stored s b (cdw s 4)).material)
    (height : mword M 1536 = Nat.toB256 (stored s b (cdw s 4)).height)
    (mgr : CanManage s b (cdw s 4)) (ok : ApprovesRetirement s b)
    (cap : (proofLen s).toNat ≤ 32768) (stack : S.length ≤ 12) (gas : 3170000 ≤ G) :
    Reaches prog s (St u (proofLen s :: proofPtr s :: Nat.toB256 0 :: retireWord s b ::
      Nat.toB256 1408 :: tag :: S) M G) t_137c_c91 (Verified b G S) := by
  let r := stored s b (cdw s 4)
  have bound : r.height < 2^8 := Nat.mod_lt _ (by decide : 0 < 256)
  refine verifier fork size wf fp id key height (mgr.enabled.same st) (by omega) (by omega) ?_
  intro v m g vs ms wm fm fields paid
  have eq : words s u = words s b := by
    have stor (a : Adr) : u.getStor a = b.getStor a := by
      show (u.state.get a).stor = (b.state.get a).stor
      rw [st]
    exact funext (sto_of_stor stor s.currentTarget)
  have pe : evmProfile s u r.id = evmProfile s b r.id := by unfold evmProfile; rw [eq]
  rw [show evmProfile s u (stored s b (cdw s 4)).id = _ from pe] at fields
  have cs := vs.trans st
  have code (a : Adr) : v.getCode a = b.getCode a := by
    unfold Devm.getCode Devm.getAcct
    rw [cs]
  refine args fork ms wm fm fields (mgr.enabled.checked.transport cs.symm)
    (by rw [code]; exact mgr.enabled.adapter) (by rw [code]; exact mgr.enabled.dependency)
    cap bound (by wroom) (by omega) ?_
  intro w N j endPtr ws paid' al inside high room ep wire
  rw [show j = j-107+107 by omega]
  refine prepare fork room al inside cap ep (by wroom) ?_
  intro R n sz wr fr _ len bytes
  have same := ws.trans cs
  unfold ApprovesRetirement at ok
  obtain ⟨c,T,h,cost,pr,ts,wt,ft,run⟩ := answer (G:=j-107)
    (adapter:=Nat.toB256 (evmProfile s b r.id).adapter)
    (x:=Nat.toB256 2880) (y:=Nat.toB256 (evmProfile s b r.id).adapter) (z:=Nat.toB256 0)
    (a:=proofLen s) (b₁:=proofPtr s) (c:=Nat.toB256 r.height) (d:=Nat.toB256 0)
    (e:=retireWord s b) (f:=Nat.toB256 r.material) (h:=Nat.toB256 2688) (tag:=Nat.toB256 5248)
    (S:=proofLen s :: proofPtr s :: Nat.toB256 0 :: retireWord s b ::
      Nat.toB256 1408 :: tag :: S)
    fork wr (by omega) (by omega) (bytes.trans wire) (ok.same same) (by wroom) (by omega)
  have low : 3172 ≤ endPtr.toNat ∧ (endPtr.toNat+28)%32=0 := by
    rw [ep]; exact endOfArgs_num cap
  have free : mword T 64 = Nat.toB256 endPtr.toNat :=
    (ft.trans fr).trans (toB256_toNat _).symm
  refine ⟨_,⟨c,T,h-33,?_,w,c,T,h-33,endPtr.toNat,same,pr,by omega,
    ⟨wt,free,by omega,by omega⟩,low.1,low.2,by omega,by omega,by omega,rfl⟩,run⟩
  rw [Nat.sub_add_cancel (by omega : 33 ≤ h)]

end Blanc.Lift.FlatSafeOwner.Live
