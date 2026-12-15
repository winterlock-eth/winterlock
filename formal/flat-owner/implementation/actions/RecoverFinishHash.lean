import FlatV.ResetBegin
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {S : List B256} {P : Outcome → Prop}

theorem finishHash (fork : CoveredFork s.benvStat.fork) (write : s.isStatic=false)
    (room : Room M f (160+50000)) (size : M.size=f+160+24) (af : (f+24)%32=0)
    (hash : kec (M.read (f+32) 128).1 = Reset.planHash s)
    (stack : S.length ≤ 24) (gas : 30000 ≤ G)
    (tail : ∀ (m : Mem) g, m.size=M.size → Room m (f+160) 50000 →
      Keeps M m f → G ≤ g+30000 →
      Reaches prog s (St (afterSstore s b (Nat.toB256 1) (Nat.toB256 (Reset.planHash s)))
        (Nat.toB256 1 :: Nat.toB256 32 :: Nat.toB256 64 :: Nat.toB256 (f+160) :: S) m g)
        (tailAt 82 t_1911_c137) P) :
    Reaches prog s (St b (Nat.toB256 (f+160) :: S) M G) (tailAt 58 t_1911_c137) P := by
  have low := room.low
  have hi := room.high
  have wf := room.wf
  have al : M.size%32=0 := by omega
  let m1 := M.write f (Nat.toB256 128).toBytes
  let m2 := m1.write 64 (Nat.toB256 (f+160)).toBytes
  have sz1 : m1.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have sz2 : m2.size = M.size := Mem.size_write_word_of_le sz1 (by omega)
  have length : mword m2 f = Nat.toB256 128 := by unfold m2 m1 mword; mem_simp
  have free : mword m2 64 = Nat.toB256 (f+160) := by unfold m2 m1 mword; mem_simp
  have sub : Nat.toB256 (f+160) - Nat.toB256 f + Nat.toB256 (2^256-32) = Nat.toB256 128 := by
    rw [sub_eq,add_eq]
    apply B256.toNat_inj
    rw [toNat_toB256',toNat_toB256']
    omega
  fpay 150
  fwalk 2
  fby rx_mloadN (i' := 64) rfl rfl al (by omega) room.free (by wroom)
  fwalk 6
  rw [show Bytes.toB256 [255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,255,224] = Nat.toB256 (2^256-32) from rfl,sub]
  fby rx_mstoreN (i' := f) (c := 3) (M' := m1)
    (by onorm) rfl (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (c := 3) (M' := m2)
    rfl sz1 (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl
  fwalk 1
  fby rx_mloadN (i' := f) (v := Nat.toB256 128) (by onorm) sz2 al (by omega) length (by wroom)
  fwalk 4
  fby rx_keccakN (i' := f+32) (sz' := 128) (c := 54) (v := Nat.toB256 (Reset.planHash s))
    (by onorm;omega) (by onorm) sz2 al (by omega) rfl
    (by unfold m2 m1; rw [keccak_eq]; mem_simp; rw [hash]) (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun _ _ _ => ?_
  refine tail m2 _ sz2 ⟨by unfold m2 m1; mem_disch,free,by omega,by omega⟩ ?_ (by omega)
  intro j l h
  unfold m2 m1 mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Recover
