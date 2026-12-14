import FlatV.LiveActiveGate
import FlatV.LiveEnabled

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {s : Sevm} {b : Devm} {M : Mem} {id G pk height : Nat}
    {tag digest ptr len : B256} {S : List B256} {P : Outcome → Prop}

def verifierArgs (len ptr digest : B256) : List B256 :=
  [len,ptr,Nat.toB256 0,digest,Nat.toB256 1408]

theorem verifierGate (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2688) (space : Room M 2688 192)
    (key : mword M 1408 = Nat.toB256 id)
    (gate : Gate s b id) (room : S.length ≤ 14) (gas : 7500 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g, u.state = b.state → m.size = 2688 →
      Room m 2688 192 → Keeps M m 2688 → G ≤ g+7500 →
      Reaches prog s (St u (verifierArgs len ptr digest ++ tag :: S) m g) t_13ef_c20 P) :
    Reaches prog s (St b (verifierArgs len ptr digest ++ tag :: S) M G) t_137c_c91 P := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size % 32 = 0 := by omega
  simp only [verifierArgs,List.cons_append,List.nil_append]
  fpay 10
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 100
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 id) (i' := 1408) rfl size (by decide)
    (by decide) key (by wroom)
  fwalk 1
  scratch0 aligned, lo
  fwalk 2
  scratch32 aligned, lo
  fwalk 3
  scratchK aligned, lo, id, 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 150
  fwalk 10
  fby rx_btz (by onorm; rw [Nat.and_comm, and_64]; have := gate.admitted; omega)
  obtain ⟨sz,sp,keep⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 5) space lo
  have low := sz.symm ▸ lo
  have al := sz.symm ▸ aligned
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 id) (i' := 1408) rfl (sz.trans size) (by decide)
    (by decide) ((keep 1408 (by decide) (by decide)).trans key) (by wroom)
  fwalk 3
  scratch0 al, low
  fwalk 2
  scratch32 al, low
  fwalk 2
  scratchK al, low, id, 6
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 50
  fwalk 5
  fby rx_bs (by onorm; rw [Nat.and_comm, and_8]; have := gate.unretired; omega)
  obtain ⟨sz',sp',keep'⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 6) sp low
  refine tail _ _ _ ?_ (sz'.trans (sz.trans size)) sp' (keep.thenKeep keep' (le_refl _)) (by omega)
  simp only [loadedState]

theorem verifierInit (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2688) (space : Room M 2688 192)
    (key : mword M 1408 = Nat.toB256 id) (material : mword M 1440 = Nat.toB256 pk)
    (depth : mword M 1536 = Nat.toB256 height)
    (room : S.length ≤ 14) (gas : 180 ≤ G)
    (tail : ∀ (m : Mem) g, m.size = 2688 → Room m 2688 192 → G ≤ g+180 →
      Reaches prog s (St b (Nat.toB256 2688 :: Nat.toB256 (mapSlot id 4) ::
       Nat.toB256 4 :: Nat.toB256 64 :: Nat.toB256 height :: Nat.toB256 128 ::
       Nat.toB256 pk :: Nat.toB256 32 :: (verifierArgs len ptr digest ++ tag :: S))
       (m.write 64 (Nat.toB256 2880).toBytes) g) (tailAt 33 t_13ef_c20) P) :
    Reaches prog s (St b (verifierArgs len ptr digest ++ tag :: S) M G) t_13ef_c20 P := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size % 32 = 0 := by omega
  obtain ⟨sz,sp,keep⟩ := scratchFrame (u := Nat.toB256 id) (v := Nat.toB256 4) space lo
  simp only [verifierArgs,List.cons_append,List.nil_append]
  fpay 180
  fwalk 5
  fby rx_mloadN (v := Nat.toB256 pk) (i' := 1440) rfl size (by decide)
    (by decide) material (by wroom)
  fwalk 4
  fby rx_mloadN (v := Nat.toB256 height) (i' := 1536) rfl size (by decide)
    (by decide) depth (by wroom)
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 id) (i' := 1408) rfl size (by decide)
    (by decide) key (by wroom)
  fwalk 3
  scratch0 aligned, lo
  fwalk 3
  scratch32 aligned, lo
  fwalk 4
  scratchK aligned, lo, id, 4
  fwalk 1
  fby rx_mloadN (v := Nat.toB256 2688) (i' := 64) rfl sz aligned (by omega) sp.free (by wroom)
  fwalk 4
  fby rx_mstoreN (i' := 64) (c := 3) rfl sz
    (by rw [memExtSize_of_le aligned lo, Nat.sub_self]) rfl
  onorm
  exact tail _ _ (sz.trans size) sp (by omega)

end Blanc.Lift.FlatSafeOwner.Live
