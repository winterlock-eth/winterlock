import FlatV.ViewHeadEncode
import FlatV.BuildState

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def headSelector : Nat := 0x6b2817f5

def headBytes (w : Nat → Nat) (group : Nat) :=
  let slot := headSlot (w 0 % 2^64) group
  abiHead (w slot) (w (slot+1) % 2^64) (w (slot+1) / 2^64 % 2^64)

theorem decodeGroup (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (width : cdw s 4 < 2^64)
    (len : S.length ≤ 10) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+125))
      t_2cb6_c71 (.returned (St b (Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 32)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (Live.arg64 (by wroom) (by decide) width) ?_
  owalk 6
  exact rx_ret

private theorem finishHead {digest epoch count : Nat} (wf : Mem.Wf M) (size : M.size = 320)
    (fp : mword M 64 = Nat.toB256 320) (a : mword M 224 = Nat.toB256 digest)
    (e : mword M 256 = Nat.toB256 epoch) (c : mword M 288 = Nat.toB256 count)
    (he : epoch < 2^64) (hc : count < 2^64) (gas : 200 ≤ G) :
    Reaches prog s (St b [Nat.toB256 224,tag] M G) t_0407_c72 (Returns (abiHead digest epoch count)) := by
  obtain ⟨m,enc,sz,free,bytes⟩ := encodeHead (s := s) (b := b) (G := G-158) (tag := tag)
    wf size fp a e c he hc
  rw [show G = G-158+158 by omega]
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size rfl (by decide) fp (by wroom)
  fwalk 4
  fby rx_callRet rfl enc
  fpay 20
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz rfl (by decide) free (by wroom)
  fwalk 4
  exact returnBytes rfl rfl sz rfl le_rfl bytes

private theorem readHeadSlots {slot : Nat} (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (size : M.size = 224) (fp : mword M 64 = Nat.toB256 224)
    (gas : 4550 ≤ G) :
    let w := sto b s.currentTarget
    Reaches prog s (St b [Nat.toB256 slot, Nat.toB256 96, Nat.toB256 32, Nat.toB256 64,
      Nat.toB256 (2^64-1), Nat.toB256 1031,tag] M G) (tailAt 52 t_0398_c170)
        (Returns (abiHead (w slot) (w (slot+1) % 2^64) (w (slot+1) / 2^64 % 2^64))) := by
  dsimp only
  fpay 25
  fwalk 1
  fby rx_mloadN (i' := 64) (v := Nat.toB256 224) (n := 224) rfl
    size rfl (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 224 fee 3
  fwalk 1
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 20
  fwalk 1
  fwrite 224 memsz 224 fee 6
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 85
  fwalk 9
  fwrite 256 memsz 256 fee 6
  fwalk 10
  fwrite 288 memsz 288 fee 6
  fwalk 1
  fby rx_jump (j := 72) (g := t_0407_c72) rfl
  onorm
  refine finishHead (by mem_disch) (by simp only [Mem.size_write_word_at,size]; decide)
    ?_ ?_ ?_ ?_ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega)
  all_goals unfold mword; mem_simp
  all_goals simp only [Nat.add_comm 1, mask64, Nat.reducePow]
  have bound := sto_lt b s.currentTarget (slot+1)
  have limit : sto b s.currentTarget (slot+1) / 2^64 < 2^256 := by omega
  simp only [Nat.reducePow] at limit
  rw [Nat.mod_eq_of_lt limit]

private theorem lookupHead (fork : CoveredFork s.benvStat.fork)
    (wf : Mem.Wf M) (size : M.size = 224) (fp : mword M 64 = Nat.toB256 224)
    (width : cdw s 4 < 2^64) (gas : 6820 ≤ G) :
    Reaches prog s (St b [Nat.toB256 0,Nat.toB256 0,Nat.toB256 96,Nat.toB256 32,Nat.toB256 64,
      Nat.toB256 (cdw s 4), Nat.toB256 1031,tag] M G) (tailAt 28 t_0398_c170)
        (Returns (headBytes (sto b s.currentTarget) (cdw s 4))) := by
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 180
  fwalk 5
  fwrite 0 memsz 224 fee 3
  fwalk 2
  fwrite 32 memsz 224 fee 3
  fwalk 2
  onorm
  rw [mask64]
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 224) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl (by decide) rfl
    (scratchHash _ (sto b s.currentTarget 0 % 2^64) 2) (by wroom)
  fwalk 4
  fwrite 0 memsz 224 fee 3
  fwalk 2
  fwrite 32 memsz 224 fee 3
  fwalk 2
  onorm
  rw [mask64, Nat.mod_eq_of_lt width]
  simp only [List.set]
  generalize key : mapSlot (sto b s.currentTarget 0 % 18446744073709551616) 2 = base
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 224) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl (by decide) rfl
    (scratchHash _ (cdw s 4) base) (by wroom)
  unfold headBytes headSlot
  have eq : sto (afterSload s b (Nat.toB256 0)) s.currentTarget = sto b s.currentTarget :=
    funext fun _ => sto_afterSload ..
  simp only [Nat.reducePow,key]
  generalize slotEq : mapSlot (cdw s 4) base = slot
  rw [← eq]
  refine readHeadSlots fork (by mem_disch) (by simp only [Mem.size_write_word_at,size]; decide) ?_ (by omega)
  unfold mword
  mem_simp
  exact fp

/-- Two nested mapping hashes select the current era and the supplied
group. The packed second slot holds the epoch below the write count. -/
theorem head (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = headSelector) (width : cdw s 4 < 2^64) (gas : 7300 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = headBytes (sto b s.currentTarget) (cdw s 4) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 170) (cost := 134) (f := t_038a_c170) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have size := startSize
  have wf := startRoom.wf
  have push := fork.rules_push0
  fpay 250
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeGroup fork lo hi width (by decide))
  fwalk 3
  fby rx_mloadN (i' := 64) rfl size rfl (by decide) startRoom.free (by wroom)
  fwalk 5
  fwrite 64 memsz 96 fee 3
  fwalk 3
  fwrite 128 memsz 96 fee 9
  fwalk 6
  fwrite 160 memsz 160 fee 6
  fwalk 5
  fwrite 192 memsz 192 fee 6
  fwalk 1
  refine lookupHead fork (by mem_disch) (by simp only [Mem.size_write_word_at,size]; decide)
    ?_ width (by omega)
  unfold mword
  onorm
  mem_simp

end Blanc.Lift.FlatSafeOwner.Views
