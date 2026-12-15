import FlatV.RecoverEntryOpening
import FlatV.RecoverEntryAccept
import FlatV.RecoverFinishReady

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false

/-- Only the plan hash is read from the state after the group update.
The plan slot must miss the two group-head writes. -/
private theorem stamp_eq {s : Sevm} {target prior auth extra : Nat} {fields w v : Nat → Nat}
    (separate : ∀ i, i < 2 → 1 % 2^256 ≠ (installHead target w+i) % 2^256)
    (head : HeadUpdate target fields w v) :
    stamp s target fields w v prior auth extra = stamp s target fields w w prior auth extra := by
  unfold stamp
  rw [head.other 1 (separate 0 (by decide)) (separate 1 (by decide))]

/-- Sufficient entry-state test for a nonzero stamp in both installation paths. -/
theorem stamp_pre {s : Sevm} {target prior auth extra : Nat} {fields w : Nat → Nat}
    (separate : ∀ i, i < 2 → 1 % 2^256 ≠ (installHead target w+i) % 2^256)
    (nz : stamp s target fields w w prior auth extra ≠ 0) :
    ∀ v, HeadUpdate target fields w v → stamp s target fields w v prior auth extra ≠ 0 := by
  intro v head
  rw [stamp_eq separate head]
  exact nz

/-- The history root uses the issuer's original root even on self-replacement. -/
theorem date_pre {s : Sevm} {target prior auth extra oldRoot : Nat} {fields w : Nat → Nat}
    (separate : ∀ i, i < 2 → 1 % 2^256 ≠ (installHead target w+i) % 2^256)
    (nz : dateHash oldRoot (stamp s target fields w w prior auth extra) s.benvStat.number ≠ 0) :
    ∀ v, HeadUpdate target fields w v →
      dateHash oldRoot (stamp s target fields w v prior auth extra) s.benvStat.number ≠ 0 := by
  intro v head
  rw [stamp_eq separate head]
  exact nz

end Blanc.Lift.FlatSafeOwner.Live.Update

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {G : Nat} {tag : B256} {S : List B256} {P : Outcome → Prop}

/-- Only entry-state data and verifier answers are assumed. The first
approval uses the issuer's stored key. The second uses the new root and
the acceptance role, with the same original era and head. -/
structure Prepared (s : Sevm) (b : Devm) (check : ApprovalRule := Approval) : Prop where
  write : s.isStatic = false
  first : SliceFits s 164
  second : SliceFits s 196
  limit : s.data.length < 2^64
  issuer : FreshRow s b (cdw s 4)
  enabled : Enabled s b (stored s b (cdw s 4)).id
  power : (stored s b (cdw s 4)).rights = 32 ∨ (stored s b (cdw s 4)).rights.testBit 0 = true
  advance : words s b 0 % 2^64 < cdw s 36
  era : cdw s 36 < 2^64
  distance : cdw s 36 - words s b 0 % 2^64 ≤ 2^32
  row : cdw s 68 < 2^128
  material : cdw s 132 ≠ 0
  reusable : words s b (mapSlot (cdw s 100) 4 + 5) % 256 = 0
  distinct : (stored s b (cdw s 4)).id ≠ cdw s 100 ∨ (stored s b (cdw s 4)).material ≠ cdw s 132
  release : check s b (stored s b (cdw s 4)).id (stored s b (cdw s 4)).material
    0 (stored s b (cdw s 4)).height (Nat.toB256 (Reset.resetHash s (words s b) 0))
    (Edit.slicePtr s 164) (Edit.sliceLen s 164)
  acceptance : check s b (cdw s 100) (cdw s 132) 0 0
    (Nat.toB256 (Reset.resetHash s (words s b) 1)) (Edit.slicePtr s 196) (Edit.sliceLen s 196)
  install : Ready s b

theorem approvals (fork : CoveredFork s.benvStat.fork) (ok : Prepared s b)
    (stack : S.length ≤ 2) (gas : 6700000 ≤ G)
    (tail : ∀ c m g j, Preserves b c → G ≤ g+6550000 → Room m j 100000 →
      j ≤ m.size → m.size ≤ j+63 → m.size%32=0 → 768 ≤ j → j ≤ 76000 → (j+24)%32=0 →
      mword m 448 = Nat.toB256 576 → mword m 480 = Nat.toB256 (stored s b (cdw s 4)).stamp →
      mword m 576 = Nat.toB256 (stored s b (cdw s 4)).id →
      Reaches prog s (St c (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0c8b_c94 P) :
    Reaches prog s (St b (Reset.args s ++ tag :: S) startMem G) t_0aad_c71 P := by
  refine opening fork ok.issuer ok.enabled ok.power ok.advance ok.era ok.distance ok.material
    ok.reusable ok.distinct stack (by omega) ?_
  intro u m h j state paid room size al lo hi ptr stamp id material height
  refine release fork state room size al lo hi ptr stamp id material height ok.issuer ok.enabled
    ok.era ok.row ok.first.cap ok.release stack (by omega) ?_
  intro v t g f kept cost space near upper aligned low high af p st z
  have lower := ok.second.1
  refine accept fork kept space near upper aligned low high af p st z ok.issuer ok.install.enabled
    ok.era ok.row ok.second.cap ok.acceptance (by omega) ok.limit stack (by omega) ?_
  intro c n k q pr spent
  exact tail c n k q pr (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Recover
