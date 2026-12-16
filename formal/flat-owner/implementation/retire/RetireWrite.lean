import FlatV.RetireStores
import FlatV.RetireManager

/-! The tail of `retireGroup` after the verifier call: the head stores, `_manager(survivor)` on the
written state, and the `GroupRetired` log. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem Effect.transport {u v : Devm} {slot : Nat}
    (hu : u.getStor = b.getStor) (hv : v.getStor = d.getStor)
    (e : Effect s u v slot) : Effect s b d slot := by
  have left := sto_of_stor (congrFun hu) s.currentTarget
  have right := sto_of_stor (congrFun hv) s.currentTarget
  rcases e with ⟨hb,hd,hn,hc,hp,ho⟩
  simp only [epochOf, left, right] at hb hd hn hc hp ho
  exact ⟨hb,hd,hn,hc,hp,ho⟩

theorem afterVerify {survivor sp group signer f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384+n)) (hg : group < 2^64) (hv : survivor < 2^128)
    (p0 : SFunc.RunCut prog s [] (St b (Nat.toB256 survivor :: Nat.toB256 sp :: Nat.toB256 group ::
      Nat.toB256 signer :: tag :: S) M G) t_0df8_c93 (.done (.returned d))) :
    ∃ u, Effect s b u (headKey s b group) ∧ (∀ x, u.getCode x = b.getCode x) ∧
      Manager s u (Nat.toB256 survivor) ∧ d.state = u.state ∧
      d.logs = b.logs ++ [groupRetiredLog s group (1 + epochOf s b (headKey s b group))] := by
  obtain ⟨u,m,g,fe,eff,log0,code,r,p⟩ := storeHead fork room hg p0
  obtain ⟨_,_,e,p⟩ := enter (k := 119) (by decide) rfl p
  have log1 := silentCall (k := 119) (by decide) rfl e
  obtain ⟨mgr,a,m1,g1,f1,sa,rfl,r1,_,_,_⟩ := manager_check (n := 32+n) fork hv
    ⟨r.wf,r.free,r.low,by have := r.high; omega⟩ e
  clear e
  obtain ⟨st,logs⟩ := emitTail r1 (by have := eff.bounded; omega) hg p
  refine ⟨u,eff,code,mgr,st.trans sa,?_⟩
  rw [logs]
  change a.logs = u.logs at log1
  rw [log1, log0]

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.afterVerify
