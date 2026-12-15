import FlatV.UpdateWriteBind
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward Edit
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {f hp G pad n start : Nat}
  {prior context authority extra : Nat} {tag : B256} {S : List B256} {P : Outcome → Prop}

private theorem linkCall {u v : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M (f+96) (192+n)) (size : M.size = f+96+pad) (al : M.size%32=0)
    (small : pad < 32) (high : f ≤ 81000)
    (ctx : mword M f = Nat.toB256 context) (auth : mword M (f+32) = Nat.toB256 authority)
    (acc : mword M (f+64) = Nat.toB256 extra)
    (nz : bindHash prior context authority extra ≠ 0)
    (stack : S.length ≤ 26) (gas : 6000 ≤ G)
    (tail : ∀ (m : Mem) g, m.size=f+288+pad → Room m (f+288) n → Keeps M m (f+96) →
      G ≤ g+6000 →
      Reaches prog s (St b (Nat.toB256 (bindHash prior context authority extra) :: Nat.toB256 0 ::
        Nat.toB256 context :: Nat.toB256 hp :: Nat.toB256 extra :: Nat.toB256 authority ::
        Nat.toB256 prior :: S) m g) t_20f0_c143 P) :
    Reaches prog s (St b (u :: Nat.toB256 f :: Nat.toB256 prior :: v :: Nat.toB256 0 ::
      Nat.toB256 context :: Nat.toB256 hp :: Nat.toB256 extra :: Nat.toB256 authority ::
      Nat.toB256 prior :: S) M G) (.callNext 153 t_20f0_c143) P := by
  obtain ⟨m,g,cost,sz,rm,k,run⟩ := bind (G := G-8) (b := b) (tag := v)
    (S := Nat.toB256 0 :: Nat.toB256 context :: Nat.toB256 hp :: Nat.toB256 extra ::
        Nat.toB256 authority :: Nat.toB256 prior :: S)
    fork room size al small (by omega) le_rfl ctx auth acc nz (by wroom) (by omega)
  rw [show G = G-8+8 by omega]
  fby rx_callRet rfl run
  exact tail m g (by omega) rm k (by omega)

theorem link {zero : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (288+n)) (size : M.size = f+pad) (al : M.size%32=0)
    (small : pad < 32) (high : f ≤ 81000)
    (nz : bindHash prior context authority extra ≠ 0)
    (stack : S.length ≤ 26) (gas : 8000 ≤ G)
    (tail : ∀ (m : Mem) g, m.size=f+288+pad → Room m (f+288) n → Keeps M m f →
      G ≤ g+8000 →
      Reaches prog s (St b (Nat.toB256 (bindHash prior context authority extra) :: Nat.toB256 0 ::
        Nat.toB256 context :: Nat.toB256 hp :: Nat.toB256 extra :: Nat.toB256 authority ::
        Nat.toB256 prior :: S) m g) t_20f0_c143 P) :
    Reaches prog s (St b (Nat.toB256 context :: zero :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: S) M G) (tailAt 19 t_20b3_c143) P := by
  have push := fork.rules_push0
  have wf := room.wf
  have low := room.low
  have wide := room.high
  fpay 80
  fwalk 6
  fby rx_mloadN (v := Nat.toB256 f) (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 4
  rw [show Bytes.toB256 [96] + Nat.toB256 f = Nat.toB256 (f+96) by
    change Nat.toB256 96 + Nat.toB256 f = _
    rw [add_eq,Nat.add_comm]]
  fby rx_mstoreN (i' := 64) (c := 3) rfl rfl (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 3
  have sz : (M.write 64 (Nat.toB256 (f+96)).toBytes).size = f+pad :=
    (scratchSize (by omega)).trans size
  rowMove sz -> a atIndex f withSize (f+32+pad) padding pad
  fpay 80
  fwalk 4
  rowMove a -> c atIndex (f+32) withSize (f+64+pad) padding pad
  fpay 80
  fwalk 4
  rowMove c -> d atIndex (f+64) withSize (f+96+pad) padding pad
  fpay 30
  fwalk 2
  refine linkCall (n := n) fork ⟨by mem_disch,?_,by omega,by omega⟩ d (by omega) small high ?_ ?_ ?_
    nz stack (by omega) ?_
  · mem_simp
  · unfold mword
    mem_simp
  · unfold mword
    mem_simp
  · unfold mword
    mem_simp
  intro m g last rm k cost
  refine tail m g last rm (Keeps.thenKeep ?_ k (by omega)) (by omega)
  intro j l h
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Update
