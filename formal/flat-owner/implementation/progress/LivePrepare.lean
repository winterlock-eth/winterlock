import FlatV.AbiMemory
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
  {endPtr adapter data unused len ptr height idx digest key row tag : B256}
  {S : List B256} {P : Outcome → Prop}

theorem endOfArgs_num (cap : len.toNat ≤ 32768) :
    let f := (endOfArgs (Nat.toB256 2916) len).toNat
    3172 ≤ f ∧ (f+28)%32 = 0 := by
  change 3172 ≤ (endOfArgs (Nat.toB256 (2880+36)) len).toNat ∧ _
  simp only [show (2916 : Nat) = 2880+36 from rfl,end_word 2880 len cap,toNat_toB256',pad]
  omega

private def payloadSize (p : B256) := p - Nat.toB256 2880 + Nat.toB256 (2^256-32)

private theorem payload_end (base : 3172 ≤ endPtr.toNat) :
    2912 + (payloadSize endPtr).toNat = endPtr.toNat := by
  have high := B256.toNat_lt endPtr
  unfold payloadSize
  rw [← toB256_toNat endPtr,sub_eq,add_eq,toNat_toB256',toB256_toNat]
  omega

/-- The wrapper writes the four-byte selector in place. Both STATICCALL
windows fit in the already allocated memory, so there is no expansion. -/
theorem prepare (fork : CoveredFork s.benvStat.fork)
    (room : Room M 2880 abiSpace) (al : M.size%32=0)
    (inside : endPtr.toNat ≤ M.size) (cap : len.toNat ≤ 32768)
    (ep : endPtr = endOfArgs (Nat.toB256 2916) len) (stack : S.length ≤ 24)
    (tail : ∀ (m : Mem) (n : B256), m.size = M.size → Mem.Wf m → mword m 64 = endPtr →
      32 ≤ m.size → 2912+n.toNat = endPtr.toNat →
      (m.read 2912 n.toNat).1 = wire M endPtr →
      Reaches prog s (St b (Nat.toB256 3000000 :: adapter :: Nat.toB256 2912 :: n ::
        Nat.toB256 0 :: Nat.toB256 32 :: Nat.toB256 2880 :: adapter :: unused ::
        len :: ptr :: height :: idx :: digest :: key :: row :: tag :: S) m G)
        (tailAt 37 t_22c8_c40) P) :
    Reaches prog s (St b (endPtr :: data :: adapter :: unused :: len :: ptr :: height ::
      idx :: digest :: key :: row :: tag :: S) M (G+107)) t_22c8_c40 P := by
  have push := fork.rules_push0
  have low : 3172 ≤ endPtr.toNat := by rw [ep]; exact (endOfArgs_num cap).1
  let m1 := M.write 2880 (payloadSize endPtr).toBytes
  let m2 := m1.write 64 endPtr.toBytes
  let word := Nat.toB256 (0x4cb63b89 * 2^224) ||| (Nat.toB256 (2^224-1) &&& mword m2 2912)
  let m3 := m2.write 2912 word.toBytes
  have wf1 : Mem.Wf m1 := room.wf.write _ _
  have wf2 : Mem.Wf m2 := wf1.write _ _
  have wf3 : Mem.Wf m3 := wf2.write _ _
  have sz1 : m1.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have sz2 : m2.size = M.size := Mem.size_write_word_of_le sz1 (by omega)
  have sz3 : m3.size = M.size := Mem.size_write_word_of_le sz2 (by omega)
  have fp : mword m3 64 = endPtr := by
    unfold mword m3 m2
    rw [read_write_disj wf2 (.inl (by decide)),read_write_self wf1 (B256.length_toBytes _).symm]
    exact B256.toB256_toBytes _
  have length : mword m3 2880 = payloadSize endPtr := by
    unfold mword m3 m2 m1
    rw [read_write_disj wf2 (.inl (by decide)),
      read_write_disj wf1 (.inr (by rw [B256.length_toBytes]; decide)),
      read_write_self room.wf (B256.length_toBytes _).symm]
    exact B256.toB256_toBytes _
  have bytes : (m3.read 2912 (payloadSize endPtr).toNat).1 = wire M endPtr := by
    have old : (M.read 64 32).2 = M := Mem.read_snd_eq_self (memExtSize_of_le al (by omega))
    have selector : (m2.read 2912 32).2 = m2 :=
      Mem.read_snd_eq_self (memExtSize_of_le (by omega) (by omega))
    unfold wire prepareCall
    simp only [old,room.free,show (Nat.toB256 2880).toNat = 2880 from rfl,
      show (Nat.toB256 2880 + Nat.toB256 32).toNat = 2912 from rfl]
    change _ = (((m2.read 2912 32).2.write 2912 word.toBytes).read 2912
      (mword ((m2.read 2912 32).2.write 2912 word.toBytes) 2880).toNat).1
    rw [selector]
    change _ = (m3.read 2912 (mword m3 2880).toNat).1
    rw [length]
  obtain ⟨o,q,done⟩ := tail m3 (payloadSize endPtr) sz3 wf3 fp (by omega)
    (payload_end low) bytes
  refine ⟨o,q,?_⟩
  owalk 3
  refine rx_mloadN (i' := 64) rfl rfl al (by omega) room.free (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := 2880) (c := 3) (M' := m1) rfl rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m2) rfl sz1
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 5
  refine rx_mloadN (i' := 2912) (v := mword m2 2912) rfl sz2 al
    (by omega) rfl (by wroom) ?_
  owalk 5
  refine rx_mstoreN (i' := 2912) (c := 3) (M' := m3) rfl sz2
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  ostep
  refine rx_mloadN (i' := 2880) rfl sz3 al (by omega) length (by wroom) ?_
  owalk 9
  exact done

end Blanc.Lift.FlatSafeOwner.Live
