import FlatV.RecoverEntryAssign

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Both root construction sites start with a blank key and then
materialize the same six words from the plan. -/
private theorem buildRoot {k : Nat} {dest : SFunc} (next : prog[k]? = some dest)
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (384+n))
    (near : f ≤ M.size) (upper : M.size ≤ f+63) (al : M.size%32=0)
    (af : (f+pad)%32=0) (small : pad<32) (high : f ≤ 78000)
    (before : p+128 ≤ f) (plan : Reset.PlanAt s M p) (stack : S.length ≤ 17) (gas : 10000 ≤ G)
    (tail : ∀ m g, G ≤ g+10000 → m.size=f+384+pad → Room m (f+384) n → Keeps M m f →
      Reset.RootAt s m (f+192) → Reaches prog s (St b (Nat.toB256 (f+192) :: S) m g) dest P) :
    Reaches prog s (St b (Nat.toB256 p :: tag :: S) M G) (goTo k (tailAt 1 t_0c0e_c12)) P := by
  rw [show 384+n = 192+(192+n) by omega] at room
  refine Update.zeroKey (F:=goTo k (tailAt 44 t_0c0e_c12))
    fork room near upper al (by omega) af small (by wroom) (by omega) ?_
  intro m g paid sz r keep _
  fpay 2
  fby rx_pop
  have pl := plan.lo
  refine assign next fork r sz (by omega) small (by omega) (by omega) pl
    ((keep _ (by omega) (by omega)).trans plan.profile)
    ((keep _ (by omega) (by omega)).trans plan.material) stack (by omega) ?_
  intro z h cost size rm hold key
  exact tail z h (by omega) size rm (keep.thenKeep hold (by omega)) key

theorem rootInstall (fork : CoveredFork s.benvStat.fork) (room : Room M f (384+n))
    (size : M.size = f+32+pad) (al : M.size%32=0) (af : (f+pad)%32=0) (small : pad<32)
    (high : f ≤ 78000) (before : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (stack : S.length ≤ 17) (gas : 12000 ≤ G)
    (tail : ∀ m g, G ≤ g+12000 → m.size=f+384+pad → Room m (f+384) n →
      Reset.RootAt s m (f+192) → Reaches prog s (St b (Nat.toB256 (f+192) :: S) m g) t_1adf_c149 P) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 6879 :: S) M G) (tailAt 148 t_1911_c137) P := by
  refine buildRoot (tag:=Nat.toB256 6879) (k:=149) (dest:=t_1adf_c149)
    rfl fork room (by omega) (by omega) al af small high before plan stack (by omega) ?_
  intro m g paid sz r _ key
  exact tail m g (by omega) sz r key

theorem root (fork : CoveredFork s.benvStat.fork) (room : Room M f (384+n))
    (size : M.size = f+pad) (al : M.size%32=0) (small : pad<32)
    (high : f ≤ 78000) (before : p+128 ≤ f) (plan : Reset.PlanAt s M p)
    (stack : S.length ≤ 17) (gas : 12000 ≤ G)
    (tail : ∀ m g, G ≤ g+12000 → m.size=f+384+pad → Room m (f+384) n → Keeps M m f →
      Reset.RootAt s m (f+192) → Reaches prog s (St b (Nat.toB256 (f+192) :: S) m g) t_0c77_c94 P) :
    Reaches prog s (St b (Nat.toB256 p :: Nat.toB256 3191 :: S) M G) t_0c0e_c12 P := by
  fpay 1
  fby rx_dest
  refine buildRoot (tag:=Nat.toB256 3191) (k:=94) (dest:=t_0c77_c94)
    rfl fork room (by omega) (by omega) al (by omega) small high before plan stack (by omega) ?_
  intro m g paid sz r keep key
  exact tail m g (by omega) sz r keep key

end Blanc.Lift.FlatSafeOwner.Live.Recover
