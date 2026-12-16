import FlatV.D6Encode
import FlatV.LiveEncodeBound
import FlatV.LivePrepare

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live.Arguments
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {G seed idx md n : Nat}
    {tag : B256} {S : List B256}

def body (M : Mem) (seed idx md n : Nat) :=
  (((((M.write 260 (Nat.toB256 0x1af00000418).toBytes).write
    292 (Nat.toB256 seed).toBytes).write 324 (Nat.toB256 idx).toBytes).write
    356 (Nat.toB256 md).toBytes).write 388 (Nat.toB256 160).toBytes).write
    420 (Nat.toB256 n).toBytes

theorem body_size (size : M.size = 288) : (body M seed idx md n).size = 480 := by
  unfold body
  simp only [Mem.size_write_word_at,size]
  rfl

theorem allocation (size : M.size = 288) :
    Window (encoded M seed idx md n (s.data.sliceD 324 n 0)) (452+n+32) := by
  refine Window.word (n := 452+n) ?_ le_rfl rfl
  change Window ((body M seed idx md n).write 452 (s.data.sliceD 324 n 0)) _
  have win : Window (body M seed idx md n) 452 :=
    ⟨by rw [body_size size]; decide,by rw [body_size size]; decide,by rw [body_size size]⟩
  exact win.more le_rfl (by rw [sliceD_length]) (.inl rfl)

private theorem copy (fork : CoveredFork s.benvStat.fork)
    (win : Window M 452) (bound : n ≤ 32768) (stack : S.length ≤ 30) (gas : 15200 ≤ G) :
    ∃ g, G ≤ g+15200 ∧ g ≤ G ∧
      SFunc.RunExact prog s (St b (Nat.toB256 452 :: Nat.toB256 324 :: Nat.toB256 n ::
        Nat.toB256 260 :: Nat.toB256 n :: Nat.toB256 324 :: Nat.toB256 md :: Nat.toB256 idx ::
        Nat.toB256 seed :: Nat.toB256 0x1af00000418 :: tag :: S) M G)
        (FlatSafeOwner.Live.tailAt 38 t_043b_c18) (.returned (St b
          (Nat.toB256 (452+n+FlatSafeOwner.pad n) :: S)
          ((M.write 452 (s.data.sliceD 324 n 0)).write (452+n) (Nat.toB256 0).toBytes) g)) := by
  let c := copyCharge M.size 452 n
  let k := memExtSize M.size 452 n
  let t := padCharge k (452+n)
  let g := G-(c+t+80)
  have pay : c+t ≤ 15100 := charges (f := 160) (by decide) win bound
  have push := fork.rules_push0
  have val : (Nat.toB256 n).toNat = n := B256.toNat_toB256_of_lt (by omega)
  refine ⟨g,by unfold g; omega,by unfold g; omega,?_⟩
  rw [show G = g+48+t+32+c by unfold g; omega]
  refine rx_calldatacopy (c := c) (M' := M.write 452 (s.data.sliceD 324 n 0)) ?_ ?_ ?_
  · rw [St.extCost_eq rfl,val]; rfl
  · rw [val]; rfl
  owalk 11
  refine rx_mstoreN (i' := 452+n) (n := k) (c := t) (by onorm; omega)
    (Mem.size_write_of_size rfl win.aligned (sliceD_length ..)) rfl rfl ?_
  owalk 15
  have aligned : (2^256-32) &&& (n+31) = n + FlatSafeOwner.pad n := by
    rw [show 2^256-32 = (2^251-1)*2^5 by decide, Nat.and_comm, and_mask]
    unfold FlatSafeOwner.pad
    omega
  simp only [Nat.reducePow,Nat.reduceSub] at aligned
  onorm
  try simp only [aligned]
  rw [show n + FlatSafeOwner.pad n + 260 + 192 = 452 + n + FlatSafeOwner.pad n by omega]
  exact rx_ret

theorem encode (fork : CoveredFork s.benvStat.fork) (size : M.size = 288)
    (sd : seed < 2^128) (ix : idx < 2^64) (bound : n ≤ 32768)
    (stack : S.length ≤ 30) (gas : 15400 ≤ G) :
    ∃ g, G ≤ g+15400 ∧ g ≤ G ∧ SFunc.RunExact prog s (St b
      (Nat.toB256 260 :: Nat.toB256 n :: Nat.toB256 324 :: Nat.toB256 md ::
        Nat.toB256 idx :: Nat.toB256 seed :: Nat.toB256 0x1af00000418 :: tag :: S) M G)
      t_043b_c18 (.returned (St b (Nat.toB256 (452+n+FlatSafeOwner.pad n) :: S)
        (encoded M seed idx md n (s.data.sliceD 324 n 0)) g)) := by
  have win : Window (body M seed idx md n) 452 :=
    ⟨by rw [body_size size]; decide,by rw [body_size size]; decide,by rw [body_size size]⟩
  obtain ⟨g,paid,less,rest⟩ := copy (G := G-130) (b := b) (tag := tag)
    (seed := seed) (idx := idx) (md := md) fork win bound stack (by omega)
  refine ⟨g,by omega,by omega,?_⟩
  rw [show G = G-130+130 by omega]
  owalk 3
  refine rx_mstoreN (i' := 260) (c := 6) rfl size rfl rfl ?_
  owalk 2
  refine rx_and (v := Nat.toB256 seed) ?_ (by wroom) ?_
  · change Nat.toB256 seed &&& Nat.toB256 (2^128-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : seed < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt sd]
  owalk 3
  refine rx_mstoreN (i' := 292) (n := 320) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; rfl) rfl rfl ?_
  owalk 2
  refine rx_and (v := Nat.toB256 idx) ?_ (by wroom) ?_
  · change Nat.toB256 idx &&& Nat.toB256 (2^64-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : idx < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^64-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt ix]
  owalk 3
  refine rx_mstoreN (i' := 324) (n := 352) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; rfl) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 356) (n := 384) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; rfl) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 388) (n := 416) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; rfl) rfl rfl ?_
  owalk 4
  refine rx_mstoreN (i' := 420) (n := 448) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; rfl) rfl rfl ?_
  owalk 5
  exact rest

end Blanc.Lift.D6Profile.Live
