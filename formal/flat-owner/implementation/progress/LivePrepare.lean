import FlatV.AbiMemory
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
  {endPtr adapter data unused len ptr height idx digest key row tag : B256}
  {S : List B256} {P : Outcome → Prop}

/-- The code `n` straight-line instructions into `f`. -/
def tailAt : Nat → SFunc → SFunc
  | 0, f => f
  | n+1, .next _ f | n+1, .dest f => tailAt n f
  | _, f => f

theorem endOfArgs_num {f : Nat} (high : f ≤ 2^32) (cap : len.toNat ≤ 32768) :
    let j := (endOfArgs (Nat.toB256 (f+36)) len).toNat
    f+292 ≤ j ∧ (j+28)%32 = f%32 := by
  simp only [end_word f len cap,toNat_toB256',pad]
  omega

private def payloadSize (f : Nat) (p : B256) := p - Nat.toB256 f + Nat.toB256 (2^256-32)

variable {f : Nat}

private theorem payload_end (base : f+292 ≤ endPtr.toNat) :
    (f+32) + (payloadSize f endPtr).toNat = endPtr.toNat := by
  have high := B256.toNat_lt endPtr
  unfold payloadSize
  rw [← toB256_toNat endPtr,sub_eq,add_eq,toNat_toB256',toB256_toNat]
  omega

/-- The wrapper writes the four-byte selector in place. Both STATICCALL
windows fit in the already allocated memory, so there is no expansion. -/
theorem prepare (fork : CoveredFork s.benvStat.fork)
    (high : f ≤ 2^32) (room : Room M f abiSpace) (al : M.size%32=0)
    (inside : endPtr.toNat ≤ M.size) (cap : len.toNat ≤ 32768)
    (ep : endPtr = endOfArgs (Nat.toB256 (f+36)) len) (stack : S.length ≤ 80)
    (tail : ∀ (m : Mem) (n : B256), m.size = M.size → Mem.Wf m → mword m 64 = endPtr →
      32 ≤ m.size → (f+32)+n.toNat = endPtr.toNat →
      (m.read (f+32) n.toNat).1 = wire M endPtr →
      Reaches prog s (St b (Nat.toB256 3000000 :: adapter :: Nat.toB256 (f+32) :: n ::
        Nat.toB256 0 :: Nat.toB256 32 :: Nat.toB256 f :: adapter :: unused ::
        len :: ptr :: height :: idx :: digest :: key :: row :: tag :: S) m G)
        (tailAt 37 t_2fc8_c61) P) :
    Reaches prog s (St b (endPtr :: data :: adapter :: unused :: len :: ptr :: height ::
      idx :: digest :: key :: row :: tag :: S) M (G+107)) t_2fc8_c61 P := by
  have push := fork.rules_push0
  have start := room.low
  have low : f+292 ≤ endPtr.toNat := by rw [ep]; exact (endOfArgs_num high cap).1
  let m1 := M.write f (payloadSize f endPtr).toBytes
  let m2 := m1.write 64 endPtr.toBytes
  let word := Nat.toB256 (0x4cb63b89 * 2^224) ||| (Nat.toB256 (2^224-1) &&& mword m2 (f+32))
  let m3 := m2.write (f+32) word.toBytes
  have wf1 : Mem.Wf m1 := room.wf.write _ _
  have wf2 : Mem.Wf m2 := wf1.write _ _
  have wf3 : Mem.Wf m3 := wf2.write _ _
  have sz1 : m1.size = M.size := Mem.size_write_word_of_le rfl (by omega)
  have sz2 : m2.size = M.size := Mem.size_write_word_of_le sz1 (by omega)
  have sz3 : m3.size = M.size := Mem.size_write_word_of_le sz2 (by omega)
  have fp : mword m3 64 = endPtr := by
    unfold mword m3 m2
    rw [read_write_disj wf2 (.inl (by omega)),read_write_self wf1 (B256.length_toBytes _).symm]
    exact B256.toB256_toBytes _
  have length : mword m3 f = payloadSize f endPtr := by
    unfold mword m3 m2 m1
    rw [read_write_disj wf2 (.inl (by omega)),
      read_write_disj wf1 (.inr (by rw [B256.length_toBytes]; omega)),
      read_write_self room.wf (B256.length_toBytes _).symm]
    exact B256.toB256_toBytes _
  have bytes : (m3.read (f+32) (payloadSize f endPtr).toNat).1 = wire M endPtr := by
    have old : (M.read 64 32).2 = M := Mem.read_snd_eq_self (memExtSize_of_le al (by omega))
    have selector : (m2.read (f+32) 32).2 = m2 :=
      Mem.read_snd_eq_self (memExtSize_of_le (by omega) (by omega))
    unfold wire prepareCall
    simp only [old,room.free,show (Nat.toB256 f).toNat = f by onorm,
      show (Nat.toB256 f + Nat.toB256 32).toNat = (f+32) by onorm]
    change _ = (((m2.read (f+32) 32).2.write (f+32) word.toBytes).read (f+32)
      (mword ((m2.read (f+32) 32).2.write (f+32) word.toBytes) f).toNat).1
    rw [selector]
    change _ = (m3.read (f+32) (mword m3 f).toNat).1
    rw [length]
  obtain ⟨o,q,done⟩ := tail m3 (payloadSize f endPtr) sz3 wf3 fp (by omega)
    (payload_end low) bytes
  refine ⟨o,q,?_⟩
  owalk 3
  refine rx_mloadN (i' := 64) rfl rfl al (by omega) room.free (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := f) (c := 3) (M' := m1) (by onorm) rfl
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m2) rfl sz1
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  owalk 5
  refine rx_mloadN (i' := (f+32)) (v := mword m2 (f+32)) (by onorm) sz2 al
    (by omega) rfl (by wroom) ?_
  owalk 5
  refine rx_mstoreN (i' := (f+32)) (c := 3) (M' := m3) (by onorm) sz2
    (by rw [memExtSize_of_le al (by omega),Nat.sub_self]) rfl ?_
  ostep
  refine rx_mloadN (i' := f) (by onorm) sz3 al (by omega) length (by wroom) ?_
  owalk 9
  onorm
  exact done

end Blanc.Lift.FlatSafeOwner.Live
