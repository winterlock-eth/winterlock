import FlatV.InitHeadEncoding
import OwnerEvm.Fwd

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner _root_.Blanc.Lift.FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b : Devm} {M : Mem} {G dest : Nat} {tag : B256}
    {S : List B256} {fields : Nat → Nat}

private theorem clipR {x n : Nat} (bits : n ≤ 256) (hx : x < 2^n) :
    Nat.toB256 x &&& Nat.toB256 (2^n-1) = Nat.toB256 x := by
  have bound : 2^n ≤ 2^256 := Nat.pow_le_pow_right (by decide) bits
  rw [and_eq,Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.mod_eq_of_lt (by omega : 2^n-1 < 2^256),
    and_low_mask,Nat.mod_eq_of_lt hx]

private theorem clipL {x n : Nat} (bits : n ≤ 256) (hx : x < 2^n) :
    Nat.toB256 (2^n-1) &&& Nat.toB256 x = Nat.toB256 x := by
  rw [and_eq,Nat.and_comm,← and_eq,clipR bits hx]

private def headBuf (M : Mem) (dest : Nat) (fields w : Nat → Nat) :=
  let k := installHead dest w
  let m := M.write 1760
    (Nat.toB256 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff).toBytes
  let m := m.write 1792 (Nat.toB256 (w k)).toBytes
  let m := m.write 1824 (Nat.toB256 (w (k+1) % 2^64)).toBytes
  let m := m.write 1856 (Nat.toB256 (w (k+1) / 2^64 % 2^64)).toBytes
  let m := m.write 1888 (Nat.toB256 dest).toBytes
  let m := m.write 1920 (Nat.toB256 (fields 0)).toBytes
  let m := m.write 1952 (Nat.toB256 (fields 32)).toBytes
  let m := m.write 1984 (Nat.toB256 (fields 64)).toBytes
  let m := m.write 2016 (Nat.toB256 (fields 96)).toBytes
  let m := m.write 2048 (Nat.toB256 (fields 128)).toBytes
  m.write 2080 (Nat.toB256 (fields 160)).toBytes

private theorem walk_head (w : Nat → Nat) (fork : CoveredFork s.benvStat.fork)
    (ht : dest < 2^128) (key : MemoryKey M 1440 fields) (fits : Widths fields)
    (wf : Mem.Wf M) (size : M.size = 1728) (len : S.length ≤ 500) :
    SFunc.RunExact cert.prog s (St b (Nat.toB256 1760 :: Nat.toB256 1440 :: Nat.toB256 dest ::
      Nat.toB256 (w (installHead dest w+1) / 2^64 % 2^64) :: Nat.toB256 (w (installHead dest w+1) % 2^64) ::
      Nat.toB256 (w (installHead dest w)) ::
      Nat.toB256 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff :: tag :: S) M (G+419))
      t_0b07_c20 (.returned (St b (Nat.toB256 2112 :: S) (headBuf M dest fields w) G)) := by
  have shifts := fork.rules_shifts
  owalk 3
  refine rx_mstoreN (i' := 1760) (c := 10) rfl size rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 1792) (n := 1792) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 7
  refine rx_and (clipL (n := 64) (by decide) (Nat.mod_lt _ (by decide))) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 1824) (n := 1824) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  ostep
  refine rx_and (clipR (n := 64) (by decide) (Nat.mod_lt _ (by decide))) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 1856) (n := 1856) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 6
  refine rx_and (clipR (by decide) ht) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 1888) (n := 1888) (c := 7)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 9
  refine rx_mloadN (v := Nat.toB256 (fields 0)) (i' := 1440) (n := 1920)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.id) (by wroom) ?_
  ostep
  refine rx_mstoreN (i' := 1920) (n := 1920) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 (fields 32)) (i' := 1472) (n := 1952)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.material) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 1952) (n := 1952) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 (fields 64)) (i' := 1504) (n := 1984)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.account) (by wroom) ?_
  owalk 5
  refine rx_and (clipL (by decide) fits.account) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 1984) (n := 1984) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 (fields 96)) (i' := 1536) (n := 2016)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.first) (by wroom) ?_
  owalk 5
  refine rx_and (clipL (by decide) fits.first) (by wroom) ?_
  owalk 3
  refine rx_mstoreN (i' := 2016) (n := 2016) (c := 7)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 (fields 128)) (i' := 1568) (n := 2048)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.depth) (by wroom) ?_
  owalk 3
  refine rx_and (clipL (by decide) fits.depth) (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := 2048) (n := 2048) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 (fields 160)) (i' := 1600) (n := 2080)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact key.mask) (by wroom) ?_
  refine rx_and (clipR (by decide) fits.mask) (by wroom) ?_
  owalk 2
  refine rx_mstoreN (i' := 2080) (n := 2080) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  refine rx_jump (j := 24) rfl ?_
  owalk 10
  exact rx_ret

/-- The constructor encodes the previous group head, destination and key as
eleven ABI words. The free pointer advances later, after the hash is read. -/
theorem build_head (w : Nat → Nat) (fork : CoveredFork s.benvStat.fork)
    (ht : dest < 2^128) (key : MemoryKey M 1440 fields) (fits : Widths fields)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1728) (size : M.size = 1728)
    (len : S.length ≤ 500) (gas : 1000 ≤ G) :
    ∃ m gas, G-1000 ≤ gas ∧ m.size = 2112 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 1728 ∧
      Keeps M m 1728 ∧ kec (m.read 1760 352).1 = installHash dest fields w ∧
      SFunc.RunExact cert.prog s (St b (Nat.toB256 1760 :: Nat.toB256 1440 :: Nat.toB256 dest ::
        Nat.toB256 (w (installHead dest w+1) / 2^64 % 2^64) :: Nat.toB256 (w (installHead dest w+1) % 2^64) ::
        Nat.toB256 (w (installHead dest w)) ::
        Nat.toB256 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff :: tag :: S) M G)
        t_0b07_c20 (.returned (St b (Nat.toB256 2112 :: S) m gas)) := by
  refine ⟨headBuf M dest fields w,G-419,by omega,?_,?_,?_,?_,?_,?_⟩
  · simp only [headBuf,Mem.size_write_word_at,size]; decide
  · unfold headBuf; mem_disch
  · unfold mword headBuf; mem_simp; exact fp
  · intro i l u
    unfold mword headBuf
    mem_simp
  · unfold headBuf
    rw [show (352:Nat) = 160 + 192 from rfl, read_split,read160,
      show (192:Nat) = 32 + 160 from rfl, read_split _ _ 32 160,read160]
    simp (disch := mem_disch) only [read_write_disj,read_write_word,Nat.reduceAdd,
      ← toU8_append,kec_toU8,← List.append_assoc,installHash,fieldBytes]
  have h := walk_head (G := G-419) (b := b) (tag := tag) w fork ht key fits wf size len
  rwa [Nat.sub_add_cancel (by omega : 419 ≤ G)] at h

end Blanc.Lift.Init.Member
