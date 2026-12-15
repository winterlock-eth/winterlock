import FlatV.LiveActiveMemory
namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {s : Sevm} {b : Devm} {M : Mem} {pk height id G f : Nat}
    {S : List B256} {P : Outcome → Prop}


private theorem writeVerifierField {i v : B256} {pc : SFunc} {j : Nat}
    (offset : i.toNat = j) (aligned : M.size % 32 = 0)
    (near : f ≤ M.size+32) (high : f+192 ≤ 50000) (atField : j+32 ≤ f+192)
    (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → (M.write j v.toBytes).size % 32 = 0 →
      f ≤ (M.write j v.toBytes).size+32 →
      Reaches prog s (St b S (M.write j v.toBytes) g) pc P) :
    Reaches prog s (St b (i :: v :: S) M G) (.next (.reg .mstore) pc) P := by
  refine Reaches.write offset aligned (by omega) (by omega) gas fun g charge => ?_
  exact k g charge (write_aligned aligned j v) (near.trans (Nat.add_le_add_right (write_ge aligned j v) _))

local macro "storeField " j:term "," a:term "," z:term "," hi:term : tactic => `(tactic|
  refine writeVerifierField (j := $j) (by onorm <;> omega) $a $z $hi (by omega)
    (by omega) fun _ _ => ?_)

theorem verifierFetch (fork : CoveredFork s.benvStat.fork)
    (near : f ≤ M.size+32) (high : f+192 ≤ 50000)
    (aligned : M.size%32=0) (room : S.length ≤ 42) (gas : 16000 ≤ G)
    (tail : ∀ (u : Devm) g, u.state = b.state → G ≤ g+16000 →
      Reaches prog s (St u (Nat.toB256 height :: Nat.toB256 pk :: Nat.toB256 f :: S)
        (profileBuffer s b M f id) g) (tailAt 97 t_14cc_c21) P) :
    Reaches prog s (St b (Nat.toB256 f :: Nat.toB256 (mapSlot id 4) ::
       Nat.toB256 4 :: Nat.toB256 64 :: Nat.toB256 height :: Nat.toB256 128 ::
       Nat.toB256 pk :: Nat.toB256 32 :: S)
       (M.write 64 (Nat.toB256 (f+192)).toBytes) G) (tailAt 33 t_14cc_c21) P := by
  have al := write_aligned aligned 64 (Nat.toB256 (f+192))
  have start := near.trans (Nat.add_le_add_right (write_ge aligned 64 (Nat.toB256 (f+192))) 32)
  fpay 20
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 5
  storeField f, al, start, high
  intro a1 z1
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  storeField f+32, a1, z1, high
  intro a2 z2
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 9
  storeField f+64, a2, z2, high
  intro a3 z3
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 3
  storeField f+96, a3, z3, high
  intro a4 z4
  fpay 20
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 6
  storeField f+128, a4, z4, high
  intro a5 z5
  fpay 20
  fwalk 4
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 40
  fwalk 7
  storeField f+160, a5, z5, high
  intro a6 z6
  onorm
  refine tail _ _ ?_ (by omega)
  simp only [loadedState]

end Blanc.Lift.FlatSafeOwner.Live
