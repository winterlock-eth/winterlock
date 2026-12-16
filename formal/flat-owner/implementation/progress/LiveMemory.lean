import FlatV.BuildWalk
import FlatV.LiveWalk

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

theorem write_ge (aligned : M.size % 32 = 0) (j : Nat) (v : B256) :
    M.size ≤ (M.write j v.toBytes).size := by
  rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
  exact memExtSize_le aligned _ _

theorem write_aligned (aligned : M.size % 32 = 0) (j : Nat) (v : B256) :
    (M.write j v.toBytes).size % 32 = 0 := by
  rw [Mem.size_write_of_size rfl aligned (B256.length_toBytes v)]
  exact memExtSize_32 aligned _ _

private theorem growth {x y : Nat} (high : x ≤ 2560) (near : x ≤ y+21) :
    3 + (3*x + x^2/512 - (3*y + y^2/512)) ≤ 300 := by
  by_cases le : x ≤ y
  · have h := Nat.mul_le_mul le le
    simp only [Nat.pow_two]; omega
  have sq := Nat.mul_le_mul near near
  simp only [Nat.add_mul,Nat.mul_add] at sq
  simp only [Nat.pow_two]
  omega

theorem write_cost {n j : Nat} (aligned : n % 32 = 0)
    (endWord : j+32 ≤ 81920) (near : j+32 ≤ n+672) :
    3 + (calculateMemoryGasCost (memExtSize n j 32) - calculateMemoryGasCost n) ≤ 300 := by
  by_cases inside : j+32 ≤ n
  · rw [memExtSize_of_le aligned inside,Nat.sub_self]; decide
  unfold calculateMemoryGasCost
  apply growth
  all_goals
    unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega

/-- A word access adding at most 21 words in the first 80 KiB. Includes
the quadratic memory expansion charge even for a non-aligned offset. -/
theorem Reaches.write {i v : B256} {j : Nat} (offset : i.toNat = j)
    (aligned : M.size % 32 = 0) (endWord : j+32 ≤ 81920) (near : j+32 ≤ M.size+672)
    (gas : 300 ≤ G)
    (k : ∀ g, G ≤ g+300 → Reaches fs s (St b S (M.write j v.toBytes) g) f P) :
    Reaches fs s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have hc := write_cost aligned endWord near
  refine Reaches.pay _ (hc.trans gas) fun g eq => ?_
  exact Reaches.back (fun _ h => rx_mstoreN offset rfl rfl rfl h) (k g (by omega))

/-! Memory steps paid from the potential `G + calculateMemoryGasCost M.size`.
A walk keeps memory below a cap `L` (a multiple of 32); every word access,
hash or log then costs its fixed charge out of the potential, and the
expansion is already counted in `calculateMemoryGasCost L`. -/

theorem calc_mono {a c : Nat} (h : a ≤ c) : calculateMemoryGasCost a ≤ calculateMemoryGasCost c := by
  unfold calculateMemoryGasCost ceilDiv gMemory
  dsimp only
  have h1 : a / 32 + (if a % 32 = 0 then 0 else 1) ≤ c / 32 + (if c % 32 = 0 then 0 else 1) := by
    split <;> split <;> omega
  have h2 := Nat.pow_le_pow_left h1 2
  have h3 := Nat.div_le_div_right (c := 512) h2
  omega

theorem memExt_cap {n i sz L : Nat} (h32 : n % 32 = 0) (hL : L % 32 = 0) (hn : n ≤ L) (hin : i + sz ≤ L) :
    memExtSize n i sz ≤ L := by
  unfold memExtSize ceilDiv
  split
  · exact hn
  · simp only [Nat.max_def]
    split <;> split <;> omega

theorem memExt_ge {n i sz : Nat} (h32 : n % 32 = 0) (hsz : 0 < sz) : i + sz ≤ memExtSize n i sz := by
  unfold memExtSize ceilDiv
  split
  · omega
  · simp only [Nat.max_def]
    split <;> split <;> omega

/-- `MSTORE` below the cap. -/
theorem Reaches.mstoreP {i v : B256} {i' L : Nat} (hi : i.toNat = i') (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hin : i' + 32 ≤ L)
    (gas : 3 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ (M' : Mem) (g : Nat), M'.size % 32 = 0 → M.size ≤ M'.size → i' + 32 ≤ M'.size → M'.size ≤ L →
      g + calculateMemoryGasCost M'.size + 3 = G + calculateMemoryGasCost M.size →
      calculateMemoryGasCost M'.size ≤ calculateMemoryGasCost L →
      (Mem.Wf M → Mem.Wf M') → (Mem.Wf M → FlatSafeOwner.mword M' i' = v) →
      (Mem.Wf M → ∀ j, j + 32 ≤ i' ∨ i' + 32 ≤ j → FlatSafeOwner.mword M' j = FlatSafeOwner.mword M j) →
      M'.size ≤ max M.size (i' + 63) →
      Reaches fs s (St b S M' g) f P) :
    Reaches fs s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have top : memExtSize M.size i' 32 ≤ max M.size (i' + 63) := by
    unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega
  have cap := memExt_cap (sz := 32) (i := i') al hL hM hin
  have ge := memExt_ge (n := M.size) (i := i') al (by decide : 0 < 32)
  have le := memExtSize_le al i' 32
  have cm := calc_mono cap
  have cm0 := calc_mono le
  refine Reaches.pay (3 + (calculateMemoryGasCost (memExtSize M.size i' 32) - calculateMemoryGasCost M.size))
    (by omega) fun g eq => ?_
  refine Reaches.mwrite hi rfl al rfl rfl fun M' sz wf val keep => k M' g ?_ ?_ ?_ ?_ ?_ ?_ wf val keep ?_
  rotate_left 6
  · rw [sz]; exact top
  · rw [sz]; exact memExtSize_32 al _ _
  · rw [sz]; exact le
  · rw [sz]; exact ge
  · rw [sz]; exact cap
  · rw [sz]; omega
  · rw [sz]; exact cm

/-- `MLOAD` of a word inside memory, out of the potential. -/
theorem Reaches.mloadP {i : B256} {i' : Nat} (hi : i.toNat = i') (al : M.size % 32 = 0)
    (hin : i' + 32 ≤ M.size) (hroom : S.length < 1024) (gas : 3 ≤ G)
    (k : ∀ g, g + 3 = G → Reaches fs s (St b (FlatSafeOwner.mword M i' :: S) M g) f P) :
    Reaches fs s (St b (i :: S) M G) (.next (.reg .mload) f) P :=
  Reaches.pay 3 gas fun g eq => Reaches.mread hi rfl al hin hroom (k g eq.symm)

/-- `KECCAK256` of a window inside memory. -/
theorem Reaches.keccakP {i sz : B256} {i' sz' : Nat} (hi : i.toNat = i') (hsz : sz.toNat = sz')
    (al : M.size % 32 = 0) (hin : i' + sz' ≤ M.size) (hroom : S.length < 1024)
    (gas : 30 + 6 * ceilDiv sz' 32 ≤ G)
    (k : ∀ g, g + (30 + 6 * ceilDiv sz' 32) = G →
      Reaches fs s (St b (Bytes.keccak (M.read i' sz').1 :: S) M g) f P) :
    Reaches fs s (St b (i :: sz :: S) M G) (.next (.reg .keccak256) f) P :=
  Reaches.pay _ gas fun g eq => Reaches.keccak hi hsz rfl al hin rfl hroom (k g eq.symm)

/-- `LOG2` of a window inside memory. -/
theorem Reaches.log2P {i sz t1 t2 : B256} {i' sz' : Nat} (hstatic : s.isStatic = false)
    (hi : i.toNat = i') (hsz : sz.toNat = sz') (al : M.size % 32 = 0) (hin : i' + sz' ≤ M.size)
    (gas : gLog + gLogdata * sz' + gLogtopic * 2 ≤ G)
    (k : ∀ g, g + (gLog + gLogdata * sz' + gLogtopic * 2) = G →
      Reaches fs s (St (b.addLog ⟨s.currentTarget, [t1, t2], (M.read i' sz').1⟩) S M g) f P) :
    Reaches fs s (St b (i :: sz :: t1 :: t2 :: S) M G) (.next (.reg (.log 2)) f) P :=
  Reaches.pay _ gas fun g eq => Reaches.back (fun _ r => rx_log2In hstatic hi hsz rfl al hin rfl r) (k g eq.symm)

end Blanc.Lift.Forward
