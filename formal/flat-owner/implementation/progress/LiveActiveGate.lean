import FlatV.LiveActiveMemory
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {s : Sevm} {b : Devm} {M : Mem} {f n id G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem scratchSize0 {u : B256} (lo : 96 ≤ M.size) :
    (M.write 0 u.toBytes).size = M.size := scratchSize (by omega)

theorem scratchSize32 {u v : B256} (lo : 96 ≤ M.size) :
    ((M.write 0 u.toBytes).write 32 v.toBytes).size = M.size := by
  rw [scratchSize,scratchSize0 lo]
  rw [scratchSize0 lo]
  omega

macro "scratch0 " a:term "," l:term : tactic => `(tactic|
  fby rx_mstoreN (i' := 0) (c := 3) rfl rfl
    (by rw [memExtSize_of_le $a (by have := $l; omega), Nat.sub_self]) rfl)

macro "scratch32 " a:term "," l:term : tactic => `(tactic|
  fby rx_mstoreN (i' := 32) (c := 3) rfl (scratchSize0 $l)
    (by rw [memExtSize_of_le $a (by have := $l; omega), Nat.sub_self]) rfl)

macro "scratchK " a:term "," l:term "," k:term "," r:num : tactic => `(tactic|
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) (v := Nat.toB256 (mapSlot $k $r))
    rfl rfl (scratchSize32 $l) $a (by have := $l; omega) rfl (scratchHash _ $k $r) (by wroom))

theorem activeGate (fork : CoveredFork s.benvStat.fork) (space : Room M f n)
    (lo : 96 ≤ M.size) (aligned : M.size % 32 = 0)
    (gate : Gate s b id) (room : S.length ≤ 40) (gas : 7500 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g x y, u.state = b.state → m.size = M.size → Room m f n →
      Keeps M m f → G ≤ g+7500 →
      Reaches prog s (St u (x :: y :: Nat.toB256 id :: tag :: S) m g) t_10fb_c18 P) :
    Reaches prog s (St b (Nat.toB256 id :: tag :: S) M G) t_10bb_c56 P := by
  have push := fork.rules_push0
  fpay 10
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 2
  scratch0 aligned, lo
  fwalk 2
  scratch32 aligned, lo
  fwalk 2
  scratchK aligned, lo, id, 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 150
  fwalk 10
  fby rx_btz (by onorm; rw [Nat.and_comm, and_64]; have := gate.admitted; omega)
  obtain ⟨sz,sp,keep⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 5) space lo
  have low := sz.symm ▸ lo
  have al := sz.symm ▸ aligned
  fwalk 4
  scratch0 al, low
  fwalk 2
  scratch32 al, low
  fwalk 2
  scratchK al, low, id, 6
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 7
  fby rx_btz (by onorm; rw [Nat.and_comm, and_8]; have := gate.unretired; omega)
  obtain ⟨sz',sp',keep'⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 6) sp low
  refine tail _ _ _ _ _ ?_ (sz'.trans sz) sp' (keep.thenKeep keep' (le_refl f)) (by omega)
  simp only [loadedState]

end Blanc.Lift.FlatSafeOwner.Live
