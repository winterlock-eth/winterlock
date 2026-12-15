import FlatV.ViewRead

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

def boolWord (v : Nat) := toU8 (be 32 (if v ≠ 0 then 1 else 0))

def boolEncoder (j : Nat) : SFunc :=
  .dest (.next (.push [64] (by decide)) (.next (.reg .mload)
    (.next (.reg (.swap 0)) (.next (.reg .iszero) (.next (.reg .iszero)
    (.next (.reg (.dup 1)) (.next (.reg .mstore) (.next (.push [32] (by decide))
    (.next (.reg .add) (.next (.push [1,219] (by decide)) (.jump j)))))))))))

/-- The active and retired entry points share this Boolean encoder. -/
theorem returnBool {v j : Nat} (last : prog[j]? = some t_01db_c115)
    (len : S.length ≤ 4) (room : Room M f 32)
    (layout : (f = 128 ∧ M.size = 96) ∨ (f = 320 ∧ M.size = 320))
    (small : v < 2^256) (gas : 400 ≤ G) :
    Reaches prog s (St b (Nat.toB256 v :: S) M G) (boolEncoder j) (Returns (boolWord v)) := by
  have wf := room.wf
  have fp := room.free
  have al : M.size%32=0 := by omega
  have size (w : B256) : (M.write f w.toBytes).size = f+32 := by
    rw [Mem.size_write_word_at]
    rcases layout with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] <;> rfl
  have free (w : B256) : mword (M.write f w.toBytes) 64 = Nat.toB256 f := by
    unfold mword
    rw [read_write_disj wf (Or.inl (by omega))]
    exact fp
  unfold boolEncoder
  fpay 40
  fwalk 2
  fby rx_mloadN (i' := 64) rfl rfl al (by omega) fp (by wroom)
  fwalk 4
  refine Reaches.write (j := f) (by onorm) al (by omega) (by omega) (by omega) fun g _ => ?_
  fpay 50
  fwalk 3
  fby rx_jump last
  fwalk 2
  fby rx_mloadN (i' := 64) rfl (size _) (by omega) (by omega) (free _) (by wroom)
  fwalk 4
  refine returnBytes (p := f) (n := 32) (by onorm) (by onorm; omega) (size _) (by omega) le_rfl ?_
  unfold boolWord
  onorm
  mem_simp

def retiredSelector : Nat := 0xa7e5b751

theorem retired (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = retiredSelector) (gas : 3100 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = boolWord (sto b s.currentTarget (mapSlot (cdw s 4) 6) % 256) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 159) (cost := 88) (f := t_0492_c159) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  let id := cdw s 4
  let m := (startMem.write 32 (Nat.toB256 6).toBytes).write 0 (Nat.toB256 id).toBytes
  have wf := startRoom.wf
  have sz : (startMem.write 32 (Nat.toB256 6).toBytes).size = 96 := by
    rw [Mem.size_write_word_at,startSize]; rfl
  have size : m.size = 96 := by unfold m; rw [Mem.size_write_word_at,sz]; rfl
  have room : Room m 128 32 := by
    unfold m
    refine ⟨by mem_disch,?_,by decide,by decide⟩
    mem_simp
    exact startRoom.free
  have hash : Bytes.keccak (m.read 0 64).1 = Nat.toB256 (mapSlot id 6) := by
    unfold m mapSlot
    rw [keccak_eq,read_64]
    mem_simp
    rw [← toU8_append]
    rfl
  have push := fork.rules_push0
  fpay 200
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeWord fork lo hi (by decide))
  fwalk 3
  fby rx_mstoreN (i' := 32) (c := 3) rfl startSize (by decide) rfl
  fwalk 3
  fby rx_mstoreN (i' := 0) (c := 3) rfl sz (by decide) rfl
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) rfl rfl size (by decide) (by decide) rfl hash (by wroom)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 30
  fwalk 3
  fby rx_jump (j := 55) (g := t_04b4_c55) rfl
  onorm
  rw [Nat.and_comm, and_8]
  refine returnBool (j := 115) rfl (by decide) room (.inl ⟨rfl,size⟩) ?_ ?_ <;> omega

theorem historyRoot_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = historySelector) (width : cdw s 4 < 2^128) (gas : 3400 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (sto b s.currentTarget (mapSlot (cdw s 4) 7))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 171) (cost := 134) (f := t_0395_c171) image fresh fork value
    lo hi sel (by decide +kernel) rfl (by decide) (by omega) ?_
  let id := cdw s 4
  let m := (startMem.write 32 (Nat.toB256 7).toBytes).write 0 (Nat.toB256 id).toBytes
  have wf := startRoom.wf
  have sz : (startMem.write 32 (Nat.toB256 7).toBytes).size = 96 := by
    rw [Mem.size_write_word_at,startSize]; rfl
  have size : m.size = 96 := by unfold m; rw [Mem.size_write_word_at,sz]; rfl
  have room : Room m 128 32 := by
    unfold m
    refine ⟨by mem_disch,?_,by decide,by decide⟩
    mem_simp
    exact startRoom.free
  have hash : Bytes.keccak (m.read 0 64).1 = Nat.toB256 (mapSlot id 7) := by
    unfold m mapSlot
    rw [keccak_eq,read_64]
    mem_simp
    rw [← toU8_append]
    rfl
  have push := fork.rules_push0
  fpay 280
  fwalk 3
  fby rx_calldatasize (by wroom)
  fwalk 2
  fby rx_callRet rfl (decodeExact fork lo hi width (by decide))
  fwalk 3
  fby rx_mstoreN (i' := 32) (c := 3) rfl startSize (by decide) rfl
  fwalk 3
  fby rx_mstoreN (i' := 0) (c := 3) rfl sz (by decide) rfl
  fwalk 2
  fby rx_keccakN (i' := 0) (sz' := 64) (c := 42) rfl rfl size (by decide) (by decide) rfl hash (by wroom)
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  have sz' (w : B256) : (m.write 128 w.toBytes).size = 160 := by
    rw [Mem.size_write_word_at,size]; decide
  have free (w : B256) : mword (m.write 128 w.toBytes) 64 = Nat.toB256 128 := by
    unfold mword
    rw [read_write_disj room.wf (Or.inl (by decide))]
    exact room.free
  fpay 160
  fwalk 1
  fby rx_jump (j := 1) (g := t_01ed_c1) rfl
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl size (by decide) (by decide) room.free (by wroom)
  fwalk 2
  fby rx_mstoreN (M := m) (i' := 128) (c := 9) rfl size (by decide) rfl
  fwalk 3
  fby rx_jump (j := 87) (g := t_01db_c87) rfl
  fwalk 2
  fby rx_mloadN (v := Nat.toB256 128) (i' := 64) rfl (sz' _) (by decide) (by decide) (free _) (by wroom)
  fwalk 4
  refine returnBytes (p := 128) (n := 32) rfl rfl (sz' _) (by decide) le_rfl ?_
  have wf' := room.wf
  onorm
  mem_simp
  rfl

end Blanc.Lift.FlatSafeOwner.Views
