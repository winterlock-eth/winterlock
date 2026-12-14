import FlatV.LiveActiveMemory
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {pk height id G : Nat}
    {S : List B256} {P : Outcome → Prop}


local macro "storeField " j:num "," n:num "," c:num "," sz:term : tactic => `(tactic|
  fby rx_mstoreN (i' := $j) (n := $n) (c := $c) rfl
    (by have sz := $sz; simp only [Mem.size_write_word_at,sz]; decide) rfl rfl)

theorem verifierFetch (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2688) (room : S.length ≤ 24) (gas : 16000 ≤ G)
    (tail : ∀ (u : Devm) g, u.state = b.state → G ≤ g+16000 →
      Reaches prog s (St u (Nat.toB256 height :: Nat.toB256 pk :: Nat.toB256 2688 :: S)
        (profileBuffer s b M 2688 id) g) (tailAt 97 t_13ef_c20) P) :
    Reaches prog s (St b (Nat.toB256 2688 :: Nat.toB256 (mapSlot id 4) ::
       Nat.toB256 4 :: Nat.toB256 64 :: Nat.toB256 height :: Nat.toB256 128 ::
       Nat.toB256 pk :: Nat.toB256 32 :: S)
       (M.write 64 (Nat.toB256 2880).toBytes) G) (tailAt 33 t_13ef_c20) P := by
  fpay 20
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 5
  storeField 2688, 2688, 7, size
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  storeField 2720, 2720, 6, size
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 9
  storeField 2752, 2752, 6, size
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 3
  storeField 2784, 2784, 7, size
  fpay 20
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  storeField 2816, 2816, 6, size
  fpay 20
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 7
  storeField 2848, 2848, 6, size
  onorm
  refine tail _ _ ?_ (by omega)
  simp only [loadedState]

end Blanc.Lift.FlatSafeOwner.Live
