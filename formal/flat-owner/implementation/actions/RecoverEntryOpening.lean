import FlatV.RecoverEntryGuard
import FlatV.RecoverEntryRow

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

theorem opening (fork : CoveredFork s.benvStat.fork)
    (fresh : FreshRow s b (cdw s 4)) (enabled : Enabled s b (stored s b (cdw s 4)).id)
    (rights : (stored s b (cdw s 4)).rights = 32 ∨ (stored s b (cdw s 4)).rights.testBit 0 = true)
    (next : words s b 0 % 2^64 < cdw s 36) (era : cdw s 36 < 2^64)
    (step : cdw s 36 - words s b 0 % 2^64 ≤ 2^32)
    (nz : cdw s 132 ≠ 0) (reuse : words s b (mapSlot (cdw s 100) 4 + 5) % 256 = 0)
    (different : (stored s b (cdw s 4)).id ≠ cdw s 100 ∨
      (stored s b (cdw s 4)).material ≠ cdw s 132)
    (stack : S.length ≤ 2) (gas : 150000 ≤ G)
    (tail : ∀ u m g f, u.state=b.state → G≤g+150000 → Room m f 2048 → m.size=f →
      f%32=0 → 768≤f → f≤2000 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      mword m 608 = Nat.toB256 (stored s b (cdw s 4)).material →
      mword m 704 = Nat.toB256 (stored s b (cdw s 4)).height →
      Reaches prog s (St u (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0be0_c12 P) :
    Reaches prog s (St b (Reset.args s ++ tag :: S) startMem G) t_0aad_c71 P := by
  refine issuer fork fresh enabled rights stack (by omega) ?_
  intro u m h j state paid room size al lo hi ptr stamp id material height
  obtain ⟨_,eq⟩ := freshSame fresh state
  have row : stored s u (cdw s 4) = stored s b (cdw s 4) := by unfold stored; rw [eq]
  refine guard fork room size al lo ptr (by rw [row]; exact id) (by rw [row]; exact material)
    (by rw [eq]; exact next) era (by rw [eq]; exact step) nz (by rw [eq]; exact reuse)
    (by rw [row]; exact different) stack (by omega) ?_
  intro v t g same cost r sz keep
  exact tail v t g j (same.trans state) (by omega) r sz al lo hi
    ((keep 448 (by decide) (by omega)).trans ptr)
    ((keep 480 (by decide) (by omega)).trans stamp)
    ((keep 576 (by decide) (by omega)).trans id)
    ((keep 608 (by decide) (by omega)).trans material)
    ((keep 704 (by decide) (by omega)).trans height)

end Blanc.Lift.FlatSafeOwner.Live.Recover
