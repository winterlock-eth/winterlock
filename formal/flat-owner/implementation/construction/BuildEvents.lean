import FlatV.BuildState

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}

private theorem eventKeyRun {tag : B256}
    (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 3264) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3136)
    (room : S.length ≤ 26) :
    Reaches prog s (St b (Nat.toB256 3136 :: Nat.toB256 1440 :: tag :: S) M (G+257))
      t_0b48_c24 (fun o => ∃ m : Mem, m.size = 3328 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 3136 ∧ o = .returned (St b (Nat.toB256 3328 :: S) m G)) := by
  have shift := fork.rules_shifts
  fwalk 8
  fread 1440 memsz 3264
  fwalk 1
  fwrite 3136 memsz 3264 fee 3
  fwalk 4
  fread 1472 memsz 3264
  fwalk 3
  fwrite 3168 memsz 3264 fee 3
  fwalk 4
  fread 1504 memsz 3264
  fwalk 9
  fwrite 3200 memsz 3264 fee 3
  fwalk 4
  fread 1536 memsz 3264
  fwalk 9
  fwrite 3232 memsz 3264 fee 3
  fwalk 4
  fread 1568 memsz 3264
  fwalk 10
  fwrite 3264 memsz 3264 fee 6
  fwalk 4
  fread 1600 memsz 3296
  fwalk 3
  fwrite 3296 memsz 3296 fee 7
  fby rx_jump (fs := prog) (j := 5) (g := t_02f9_c5) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,by mem_disch,?_,rfl⟩
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

private def dateData (M : Mem) (stamp height : Nat) :=
  let m := M.write 3008 (Nat.toB256 0x1a4fa41226f4b60c1600a2f9251868b6eaae415c979afe959889aa0b0e926cdc).toBytes
  let m := m.write 3040 (Nat.toB256 0).toBytes
  let m := m.write 3072 (Nat.toB256 stamp).toBytes
  let m := m.write 3104 (Nat.toB256 height).toBytes
  let m := m.write 2976 (Nat.toB256 128).toBytes
  m.write 64 (Nat.toB256 3136).toBytes

private theorem build_date {stamp : Nat} {tag : B256}
    (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2976) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2976)
    (nz : Edit.dateHash 0 stamp s.benvStat.number ≠ 0) (room : S.length ≤ 32) :
    ∃ m, m.size = 3136 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 3136 ∧
      SFunc.RunExact prog s (St b (s.benvStat.number.toB256 :: Nat.toB256 stamp :: Nat.toB256 0 ::
        tag :: S) M (G+264)) t_09ab_c23
        (.returned (St b (Nat.toB256 (Edit.dateHash 0 stamp s.benvStat.number) :: S) m G)) := by
  let m := dateData M stamp s.benvStat.number
  have sz : m.size = 3136 := by simp only [m,dateData,Mem.size_write_word_at,size]; decide
  have bytes : Bytes.keccak (m.read 3008 128).1 = Nat.toB256 (Edit.dateHash 0 stamp s.benvStat.number) := by
    rw [keccak_eq]
    unfold m dateData
    simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,Edit.dateHash]
  refine ⟨m,sz,by unfold m dateData; mem_disch,by unfold mword m dateData; mem_simp,?_⟩
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  owalk 3
  refine rx_mloadN (i' := 64) (v := Nat.toB256 2976) rfl size (by decide)
    (by decide) fp (by wroom) ?_
  owalk 4
  refine rx_mstoreN (i' := 3008) (c := 10) rfl size rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 3040) (n := 3040) (c := 7) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 3072) (n := 3072) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_mstoreN (i' := 3104) (n := 3104) (c := 6) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 5
  refine rx_mloadN (i' := 64) (v := Nat.toB256 2976) (n := 3136) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact fp) (by wroom) ?_
  owalk 6
  refine rx_mstoreN (i' := 2976) (n := 3136) (c := 3) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 2
  refine rx_mstoreN (i' := 64) (n := 3136) (c := 3) (M' := m) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
  owalk 1
  refine rx_mloadN (i' := 2976) (v := Nat.toB256 128) rfl sz (by decide)
    (by decide) (by unfold m dateData; mem_simp) (by wroom) ?_
  owalk 3
  refine rx_keccakN (i' := 3008) (sz' := 128) (c := 54) rfl rfl sz
    (by decide) (by decide) rfl bytes (by wroom) ?_
  owalk 8
  refine rx_branch_succ ?_ ?_
  · have hb : Edit.dateHash 0 stamp s.benvStat.number < 2^256 := Hk_lt _
    onorm
    omega
  owalk 6
  exact rx_ret

private def Printed (G : Nat) (S : List B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (m : Mem), Pinned u ∧ m.size = 3328 ∧ Mem.Wf m ∧
    mword m 64 = Nat.toB256 3136 ∧ o = .returned (St u S m G)

private theorem printKey {x a hp c t e v h z y : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 3264) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3136)
    (pin : Pinned b) (room : S.length ≤ 12) :
    Reaches prog s (St b (Nat.toB256 2888 :: Nat.toB256 3136 :: Nat.toB256 1440 ::
      Nat.toB256 2070 :: z :: y :: x :: x :: a :: hp :: c :: t :: e :: Nat.toB256 0 ::
      Nat.toB256 1440 :: v :: h :: S) M (G+3346)) (.callNext 24 t_0816_c19) (Printed G S) := by
  obtain ⟨_,⟨m,sz,wm,fm,rfl⟩,key⟩ := eventKeyRun (b := b) (G := G+3081)
    (S := z :: y :: x :: x :: a :: hp :: c :: t :: e :: Nat.toB256 0 :: Nat.toB256 1440 :: v :: h :: S)
    (tag := Nat.toB256 2070) fork size wf fp (by wroom)
  fby rx_callRet rfl key
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz (by decide) (by decide) fm (by wroom)
  fwalk 4
  fby rx_log3In (i' := 3136) (sz' := 192) (c := 3036) write rfl rfl sz
    (by decide) (by decide) rfl
  fwalk 9
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,m,?_,sz,wm,fm,rfl⟩
  unfold Pinned; rw [hash_log]; exact pin

private theorem printBoth {x a hp c t e v h : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 3136) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3136)
    (pin : Pinned b) (room : S.length ≤ 12) :
    Reaches prog s (St b (Nat.toB256 64 :: Nat.toB256 32 :: x :: a :: hp :: c :: t :: e ::
      Nat.toB256 0 :: Nat.toB256 1440 :: v :: h :: S) M (G+6036)) (tailAt 26 t_0776_c19)
      (Printed G S) := by
  have shift := fork.rules_shifts
  fwalk 1
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 2
  fwrite 3136 memsz 3136 fee 7
  fwalk 5
  fwrite 3168 memsz 3168 fee 6
  fwalk 4
  fwrite 3200 memsz 3200 fee 6
  fby rx_number (by wroom)
  fwalk 3
  fwrite 3232 memsz 3232 fee 7
  fwalk 9
  fread 64 memsz 3264
  unfold mword at fp
  mem_simp
  rw [fp]
  fwalk 4
  fby rx_log3In (i' := 3136) (sz' := 128) (n := 3264) (c := 2524) write rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl
  fwalk 11
  fread 64 memsz 3264
  mem_simp
  rw [fp]
  fwalk 4
  refine printKey fork write ?_ ?_ ?_ ?_ room
  · simp only [Mem.size_write_word_at,size]; decide
  · mem_disch
  · unfold mword; mem_simp; exact fp
  unfold Pinned; rw [hash_log]; exact pin

theorem build_events {k q a hp c t e v h : B256} {stamp : Nat}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 2976) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2976)
    (nz : Edit.dateHash 0 stamp s.benvStat.number ≠ 0)
    (pin : Pinned b) (room : S.length ≤ 12) (gas : 30000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), Pinned u ∧ m.size = 3328 ∧ Mem.Wf m ∧
      mword m 64 = Nat.toB256 3136 ∧ G ≤ g+30000 ∧
      SFunc.RunExact prog s (St b (k :: q :: Nat.toB256 stamp :: a :: hp :: c :: t :: e ::
        Nat.toB256 0 :: Nat.toB256 1440 :: v :: h :: S) M G) (tailAt 306 t_05da_c19)
        (.returned (St u S m g)) := by
  suffices reaches : Reaches prog s (St b (k :: q :: Nat.toB256 stamp :: a :: hp :: c :: t :: e ::
      Nat.toB256 0 :: Nat.toB256 1440 :: v :: h :: S) M G) (tailAt 306 t_05da_c19)
      (fun o => ∃ g, G ≤ g+30000 ∧ Printed g S o) by
    obtain ⟨_,⟨g,budget,u,m,pin',sz,wm,fm,rfl⟩,run⟩ := reaches
    exact ⟨u,m,g,pin',sz,wm,fm,budget,run⟩
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  obtain ⟨m,sz,wm,fm,run⟩ := build_date (b := b) (G := G-305) (tag := Nat.toB256 1910)
    (S := Nat.toB256 stamp :: a :: hp :: c :: t :: e :: Nat.toB256 0 :: Nat.toB256 1440 :: v :: h :: S)
    fork size wf fp nz (by wroom)
  rw [show G = G-305+305 by omega]
  fwalk 6
  fby rx_number (by wroom)
  fwalk 5
  fby rx_callRet (fs := prog) (j := 23) rfl run
  fpay 111
  fwalk 11
  fwrite 0 memsz 3136 fee 3
  fwalk 4
  fwrite 32 memsz 3136 fee 3
  fwalk 4
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 3136) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,sz]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 3
  refine Reaches.sstore fork write (by omega) fun g _ _ => ?_
  refine Reaches.pay 6036 (by omega) fun g' _ => ?_
  suffices done : Reaches prog s _ _ (Printed g' S) by
    obtain ⟨o,logs,path⟩ := done
    exact ⟨o,⟨g',by omega,logs⟩,path⟩
  refine printBoth fork write ?_ (by mem_disch) ?_ ?_ room
  · simp only [Mem.size_write_word_at,sz]; decide
  · unfold mword; mem_simp; exact fm
  unfold Pinned; rw [hash_store]; exact pin

end Blanc.Lift.Init.Member
