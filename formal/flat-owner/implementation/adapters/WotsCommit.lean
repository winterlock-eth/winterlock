import FlatV.WotsChild
import FlatV.LiveEntry
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.D6Profile.Live
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner.Live
set_option autoImplicit false
set_option maxHeartbeats 2100000
variable {s : Sevm} {b : Devm} {G seed root : Nat} {tag : B256}
    {S : List B256} {o : Outcome}

private theorem hash (fork : CoveredFork s.benvStat.fork) (bound : seed < 2^128)
    (room : S.length ≤ 24) :
    ∃ m, m.size = 256 ∧ Mem.Wf m ∧ FlatSafeOwner.mword m 64 = Nat.toB256 256 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 seed :: Nat.toB256 root :: tag :: S)
        startMem (G+213)) t_0201_c14
        (.returned (St b (Nat.toB256 (keyOf root seed) :: S) m G)) := by
  let m1 := startMem.write 160 (Nat.toB256
    0x8f359b954d7f6b5f8098a59ef74dfd558e55b643f104acc44fc1bcb95b1ff781).toBytes
  let m2 := m1.write 192 (Nat.toB256 root).toBytes
  let m3 := m2.write 224 (Nat.toB256 seed).toBytes
  let m4 := m3.write 128 (Nat.toB256 96).toBytes
  let m5 := m4.write 64 (Nat.toB256 256).toBytes
  have sz1 : m1.size = 192 := by unfold m1; rw [Mem.size_write_word_at,startSize]; rfl
  have sz2 : m2.size = 224 := by unfold m2; rw [Mem.size_write_word_at,sz1]; rfl
  have sz3 : m3.size = 256 := by unfold m3; rw [Mem.size_write_word_at,sz2]; rfl
  have sz4 : m4.size = 256 := by unfold m4; rw [Mem.size_write_word_at,sz3]; rfl
  have sz5 : m5.size = 256 := by unfold m5; rw [Mem.size_write_word_at,sz4]; rfl
  have wf := startRoom.wf
  have fp := startRoom.free
  have free : FlatSafeOwner.mword m3 64 = Nat.toB256 128 := by
    unfold m3 m2 m1 FlatSafeOwner.mword
    mem_simp
    exact fp
  have length : FlatSafeOwner.mword m5 128 = Nat.toB256 96 := by
    unfold m5 m4 m3 m2 m1 FlatSafeOwner.mword
    mem_simp
  suffices ∃ word, SFunc.RunExact prog s (St b (Nat.toB256 seed :: Nat.toB256 root :: tag :: S)
      startMem (G+213)) t_0201_c14 (.returned (St b (word :: S) m5 G)) by
    obtain ⟨word,run⟩ := this
    obtain ⟨m,g,eq,wm,fm⟩ := commit wf fp bound (Init.Member.erase_exact run)
    have mem : m5 = m := congrArg Devm.memory eq
    have top : word = Nat.toB256 (keyOf root seed) :=
      (List.cons.inj (show word :: S = _ from congrArg Devm.stack eq)).1
    subst m word
    exact ⟨m5,sz5,wm,fm,run⟩
  have push := fork.rules_push0
  refine ⟨Bytes.keccak (m5.read 160 96).1,?_⟩
  owalk 3
  refine rx_mloadN (i' := 64) rfl startSize (by decide) (by decide) fp (by wroom) ?_
  owalk 4
  refine rx_mstoreN (i' := 160) (c := 12) (M' := m1) rfl startSize rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 192) (c := 6) (M' := m2) rfl sz1 rfl rfl ?_
  owalk 2
  refine rx_and (v := Nat.toB256 seed) ?_ (by wroom) ?_
  · change Nat.toB256 seed &&& Nat.toB256 (2^128-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : seed < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^128-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt bound]
  owalk 3
  refine rx_mstoreN (i' := 224) (c := 6) (M' := m3) rfl sz2 rfl rfl ?_
  owalk 5
  refine rx_mloadN (i' := 64) rfl sz3 (by decide) (by decide) free (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := 128) (c := 3) (M' := m4) rfl sz3 rfl rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (c := 3) (M' := m5) rfl sz4 rfl rfl ?_
  ostep
  refine rx_mloadN (i' := 128) rfl sz5 (by decide) (by decide) length (by wroom) ?_
  owalk 3
  refine rx_keccakN (i' := 160) (sz' := 96) (c := 48)
    rfl rfl sz5 (by decide) (by decide) rfl rfl (by wroom) ?_
  owalk 7
  simp only [List.set]
  exact rx_ret

theorem bindKey {P : Outcome → Prop} (fork : CoveredFork s.benvStat.fork) (v : Valid s) (room : S.length ≤ 8)
    (tail : ∀ m, m.size = 256 → Mem.Wf m → FlatSafeOwner.mword m 64 = Nat.toB256 256 →
      Forward.Reaches prog s (St b (Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
        Nat.toB256 0 :: (args s ++ S)) m G) t_015b_c7 P) :
    Forward.Reaches prog s (St b (0 :: Nat.toB256 (cdw s 292) :: Nat.toB256 (cdw s 260) ::
      Nat.toB256 0 :: (args s ++ S)) startMem (G+262)) t_013e_c6 P := by
  obtain ⟨m,sz,wf,fp,r⟩ := hash (G := G+24) (b := b) (root := cdw s 260)
    (tag := Nat.toB256 329) (S := Nat.toB256 (cdw s 68) :: Nat.toB256 (cdw s 292) ::
      Nat.toB256 (cdw s 260) :: Nat.toB256 0 :: (args s ++ S)) fork v.seed
      (by simp [args]; omega)
  obtain ⟨o,good,h⟩ := tail m sz wf fp
  refine ⟨o,good,?_⟩
  simp only [args,List.cons_append,List.nil_append] at r ⊢
  owalk 6
  refine rx_callRet rfl r ?_
  owalk 6
  refine rx_bs ?_ h
  rw [v.key]
  simp only [B256.eqCheck,ite_true]
  decide

end Blanc.Lift.D6Profile.Live
