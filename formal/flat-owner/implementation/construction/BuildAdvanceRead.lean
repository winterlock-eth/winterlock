import FlatV.BuildHead
import FlatV.BuildAdvanceTail

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner FlatSafeOwner.Edit Forward
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b : Devm} {M : Mem} {G slot : Nat} {tag : B256}
    {S : List B256} {fields : Nat → Nat}

private theorem advance_call {start : Nat} (w : Nat → Nat)
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1728) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1728)
    (key : MemoryKey M 1440 fields) (fits : Widths fields)
    (blank : words s b (installHead 0 w+1) = 0)
    (pin : Pinned b) (len : S.length ≤ 24) (gas : 61000 ≤ G) (spent : start ≤ G+7500) :
    Reaches cert.prog s (St b (Nat.toB256 2823 :: Nat.toB256 1760 :: Nat.toB256 1440 :: Nat.toB256 0 ::
      Nat.toB256 (w (installHead 0 w+1) / 2^64 % 2^64) :: Nat.toB256 (w (installHead 0 w+1) % 2^64) ::
      Nat.toB256 (w (installHead 0 w)) ::
      Nat.toB256 0x29f50163255a203ae2ad7b7ec98051abeedcfd6ddc1f415507f3809ff95b99ff :: Nat.toB256 2191 ::
      Nat.toB256 (installHead 0 w) :: Nat.toB256 1632 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M (G+8))
      (.callNext 20 t_088f_c18) (AdvanceOut start S) := by
  obtain ⟨m,g,left,sz,wf',fp',_,_,enc⟩ := build_head (b := b) (G := G) (tag := Nat.toB256 2191)
    (S := Nat.toB256 (installHead 0 w) :: Nat.toB256 1632 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S)
    (dest := 0) w fork (by decide) key fits wf fp size (by wroom) (by omega)
  fby rx_callRet rfl enc
  exact advance_tail fork write sz wf' fp' blank pin len (by omega) (by omega)

theorem advance_reaches (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (size : M.size = 1632) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 1632) (key : MemoryKey M 1440 fields) (fits : Widths fields)
    (blank : words s b (installHead 0 (words s b)+1) = 0)
    (pin : Pinned b) (len : S.length ≤ 24) (gas : 70000 ≤ G) :
    Reaches cert.prog s (St b (Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G)
      t_07fc_c18 (AdvanceOut G S) := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 120
  fwalk 3
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 1632 fee 3
  fwalk 3
  fwrite 1632 memsz 1632 fee 6
  fwalk 6
  fwrite 1664 memsz 1664 fee 6
  fwalk 5
  fwrite 1696 memsz 1696 fee 6
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 200
  fwalk 9
  fwrite 0 memsz 1728 fee 3
  fwalk 2
  fwrite 32 memsz 1728 fee 3
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 1728) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 6
  fwrite 0 memsz 1728 fee 3
  fwalk 1
  fwrite 32 memsz 1728 fee 3
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 1728) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 20
  fwalk 3
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 120
  fwalk 1
  fby rx_mloadN (i' := 64) (v := Nat.toB256 1728) (n := 1728) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; rfl) (by wroom)
  fwalk 28
  onorm
  simp only [scratch,mask64,List.set]
  onorm
  have cut (x : Nat) : x % 2^256 % 2^64 = x % 2^64 := by omega
  simp only [Nat.reducePow] at cut
  simp only [cut]
  refine advance_call (sto b s.currentTarget) fork write ?_ ?_ ?_ ?_ fits ?_ ?_ len (by omega) (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · mem_disch
  · unfold mword; mem_simp
  · refine key.transport ?_ (by decide) (by decide : 1440+192 ≤ 1632)
    intro i l u
    unfold mword
    mem_simp
  · unfold FlatSafeOwner.words
    simp only [sto_afterSload]
    exact blank
  unfold Pinned
  simp only [hash_load]
  exact pin

end Blanc.Lift.Init.Member
