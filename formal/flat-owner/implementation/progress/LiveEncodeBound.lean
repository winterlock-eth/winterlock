import FlatV.AbiMemory
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Arguments
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {M : Mem} {dep params key digest idx height ptr len : B256}
    {f n j k : Nat}

/-- The current size is the first full word boundary at or past n. -/
structure Window (m : Mem) (n : Nat) : Prop where
  lo : n ≤ m.size
  hi : m.size ≤ n+31
  aligned : m.size%32=0

theorem Window.eq (h : Window M n) : M.size = ceil32 n := by
  obtain ⟨l,u,a⟩ := h
  unfold ceil32
  split <;> omega

theorem Window.more {bs : Bytes} (h : Window M n) (start : n ≤ j)
    (last : j+bs.length = k) (touch : j = n ∨ 0 < bs.length) :
    Window (M.write j bs) k := by
  obtain ⟨l,u,a⟩ := h
  constructor <;> rw [Mem.size_write_of_size rfl a rfl]
  · unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega
  · unfold memExtSize ceilDiv
    simp only [Nat.max_def]
    split_ifs <;> omega
  exact memExtSize_32 a _ _

theorem Window.word {v : B256} (h : Window M n) (start : n ≤ j) (last : j+32 = k) :
    Window (M.write j v.toBytes) k :=
  h.more start (by rwa [B256.length_toBytes]) (Or.inr (by rw [B256.length_toBytes]; decide))

theorem Window.copy (h : Window M n) (s : Sevm) (ptr len : B256) :
    Window (M.write n (s.data.sliceD ptr.toNat len.toNat 0)) (n+len.toNat) :=
  h.more le_rfl (by rw [sliceD_length]) (.inl rfl)

theorem padIndex (hi : f ≤ 50000) (bound : len.toNat ≤ 32768) :
    (Nat.toB256 256 + (len + Nat.toB256 (f+36))).toNat = f+292+len.toNat := by
  rw [B256.toNat_add,B256.toNat_add]
  simp only [toNat_toB256',Nat.lo]
  omega

theorem encoded_window (hi : f ≤ 50000) (size : f ≤ M.size) (upper : M.size ≤ f+31)
    (aligned : M.size%32=0) (bound : len.toNat ≤ 32768) :
    Window (encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len)
      (f+324+len.toNat) := by
  unfold encodeArgs
  rw [padIndex hi bound]
  onorm
  refine Window.word (n := f+292+len.toNat) ?_ le_rfl (by omega)
  apply Window.copy
  refine Window.word (n := f+260) ?_ le_rfl rfl
  refine Window.word (n := f+228) ?_ le_rfl rfl
  refine Window.word (n := f+196) ?_ le_rfl rfl
  refine Window.word (n := f+164) ?_ le_rfl rfl
  refine Window.word (n := f+132) ?_ le_rfl rfl
  refine Window.word (n := f+100) ?_ le_rfl rfl
  refine Window.word (n := f+68) ?_ le_rfl rfl
  exact Window.word ⟨size,upper,aligned⟩ (by omega) rfl

theorem encoded_size (hi : f ≤ 50000) (size : f ≤ M.size) (upper : M.size ≤ f+31)
    (aligned : M.size%32=0) (bound : len.toNat ≤ 32768) :
    (encodeArgs s M (Nat.toB256 (f+36)) dep params key digest idx height ptr len).size =
      ceil32 (f+324+len.toNat) :=
  (encoded_window hi size upper aligned bound).eq

def copyCharge (n j l : Nat) := gVerylow + gasCopy * ceilDiv l 32 +
  (calculateMemoryGasCost (memExtSize n j l) - calculateMemoryGasCost n)
def padCharge (n j : Nat) := 3 +
  (calculateMemoryGasCost (memExtSize n j 32) - calculateMemoryGasCost n)

private theorem ceil_mono {x y : Nat} (le : x ≤ y) : ceilDiv x 32 ≤ ceilDiv y 32 := by
  unfold ceilDiv; split_ifs <;> omega

private theorem cost_mono {x y : Nat} (le : x ≤ y) :
    calculateMemoryGasCost x ≤ calculateMemoryGasCost y := by
  have cmp := ceil_mono le
  have sq := Nat.mul_le_mul cmp cmp
  simp only [calculateMemoryGasCost,gMemory,Nat.pow_two]
  omega

private theorem cost_growth {x y : Nat} (hi : x ≤ 50400) (near : y ≤ x+33000) :
    calculateMemoryGasCost y ≤ calculateMemoryGasCost x + 12000 := by
  have a : ceilDiv x 32 ≤ 1575 := by unfold ceilDiv; split <;> omega
  have b : ceilDiv y 32 ≤ ceilDiv x 32 + 1032 := by unfold ceilDiv; split_ifs <;> omega
  have sq := Nat.mul_le_mul b b
  simp only [Nat.add_mul,Nat.mul_add] at sq
  simp only [calculateMemoryGasCost,gMemory,Nat.pow_two]
  omega

theorem charges {l : Nat} (hi : f ≤ 50000) (win : Window M (f+292)) (bound : l ≤ 32768) :
    let j := f+292
    copyCharge M.size j l + padCharge (memExtSize M.size j l) (j+l) ≤ 15100 := by
  obtain ⟨low,high,al⟩ := win
  let j := f+292
  let x := memExtSize M.size j l
  let y := memExtSize x (j+l) 32
  have c1 : M.size ≤ x := memExtSize_le al _ _
  have c2 : x ≤ y := memExtSize_le (memExtSize_32 al _ _) _ _
  have near1 : x ≤ M.size+l+31 := by
    unfold x j memExtSize ceilDiv; simp only [Nat.max_def]; split_ifs <;> omega
  have near2 : y ≤ M.size+33000 := by
    unfold y j memExtSize ceilDiv; simp only [Nat.max_def]; split_ifs <;> omega
  have q := cost_growth (by omega : M.size ≤ 50400) near2
  have a := cost_mono c1
  have b := cost_mono c2
  have cl : ceilDiv l 32 ≤ 1024 := by unfold ceilDiv; split <;> omega
  dsimp only [y,x,j] at q a b
  simp only [copyCharge,padCharge,gVerylow,gasCopy]

  omega

end Blanc.Lift.FlatSafeOwner.Live.Arguments
