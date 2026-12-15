import FlatV.LiveCommitEvent
import FlatV.BuildState

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.Init.Member (hash_load hash_store)
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f n a k G : Nat} {S : List B256}

theorem code_store (s : Sevm) (b : Devm) (k v : B256) (a : Adr) :
    (afterSstore s b k v).getCode a = b.getCode a := by
  obtain ⟨_,h⟩ := afterSstore_getAcct (sevm := s) (b := b) (key := k) (value := v) a
  unfold Devm.getCode
  rw [h]

theorem code_load (s : Sevm) (b : Devm) (k : B256) (a : Adr) :
    (afterSload s b k).getCode a = b.getCode a := by
  unfold afterSload
  split <;> rfl

theorem CheckAfter.load (check : CheckAfter s b M f n a k) (j : B256) :
    CheckAfter s (afterSload s b j) M f n a k := by
  intro c N g tag T eff code hash
  refine check c N g tag T (eff.transport (funext fun _ => afterSload_getStor ..) rfl) ?_ ?_
  · intro i
    rw [code,code_load]
  · intro i
    rw [hash,hash_load]

theorem CheckAfter.memory {N : Mem} (check : CheckAfter s b M f n a k) (size : N.size = M.size) :
    CheckAfter s b N f n a k := by
  intro c V g tag T eff code hash sz room stack gas
  exact check c V g tag T eff code hash (sz.trans size) room stack gas

theorem commitManager {c : Devm} {tag next l ptr group z t : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (room : Room M f (1152+n)) (high : f+1152 ≤ 65536)
    (stack : S.length ≤ 10)
    (gas : 80008 ≤ G) (check : CheckAfter s b M f n a k)
    (eff : Effect s b c k) (code : ∀ i, c.getCode i = b.getCode i)
    (hash : ∀ i, extHash c i = extHash b i) :
    Reaches prog s (St c (next :: Nat.toB256 a :: tag :: Nat.toB256 k :: Nat.toB256 a ::
      l :: ptr :: group :: z :: t :: S) M G) (.callNext 89 t_11bd_c57) (CommitDone S G 80008) := by
  obtain ⟨u,m,h,cost,size,align,wf,fp,run⟩ := check c M (G-8) tag (Nat.toB256 k :: Nat.toB256 a ::
      l :: ptr :: group :: z :: t :: S) eff code hash rfl room (by wroom) (by omega)
  have low := room.low
  obtain ⟨o,⟨d,V,g,paid,rfl⟩,done⟩ := commitEvent (b := u) (S := S) (G := h)
    (k := Nat.toB256 k) (a := Nat.toB256 a) (l := l) (ptr := ptr) (group := group)
    (z := z) (t := t) fork write wf fp (by omega) (by omega) (by omega)
    align stack (by omega)
  refine ⟨_,⟨d,V,g,by omega,rfl⟩,?_⟩
  have pay : G-8+8 = G := by omega
  have exactRun := rx_callRet (d := next) (j := 89) rfl run done
  rwa [pay] at exactRun

end Blanc.Lift.FlatSafeOwner.Live
