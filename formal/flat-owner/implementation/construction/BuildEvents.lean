import FlatV.BuildAdmit
import FlatV.InitRowEvents

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256}

private theorem eventKeyRun {tag : B256}
    (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 3072) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2976)
    (room : S.length ≤ 24) :
    Reaches prog s (St b (Nat.toB256 2976 :: Nat.toB256 1440 :: tag :: S) M (G+260))
      t_0aac_c26 (fun o => ∃ m : Mem, m.size = 3168 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 2976 ∧ o = .returned (St b (Nat.toB256 3168 :: S) m G)) := by
  have shift := fork.rules_shifts
  fwalk 8
  fread 1440 memsz 3072
  fwalk 1
  fwrite 2976 memsz 3072 fee 3
  fwalk 4
  fread 1472 memsz 3072
  fwalk 3
  fwrite 3008 memsz 3072 fee 3
  fwalk 4
  fread 1504 memsz 3072
  fwalk 9
  fwrite 3040 memsz 3072 fee 3
  fwalk 4
  fread 1536 memsz 3072
  fwalk 9
  fwrite 3072 memsz 3072 fee 6
  fwalk 4
  fread 1568 memsz 3104
  fwalk 10
  fwrite 3104 memsz 3104 fee 6
  fwalk 4
  fread 1600 memsz 3136
  fwalk 3
  fwrite 3136 memsz 3136 fee 7
  fby rx_jump (fs := prog) (j := 5) (g := t_02f8_c5) rfl
  fwalk 5
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,by mem_disch,?_,rfl⟩
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

private theorem eventTail {x a hp c t e v h z y w : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 3072) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2976)
    (pin : Pinned b) (room : S.length ≤ 12) :
    Reaches prog s (St b (Nat.toB256 3072 :: z :: y :: w :: x :: a :: hp :: c :: t :: e ::
      Nat.toB256 1440 :: v :: h :: S) M (G+5682)) t_07a8_c23
      (fun o => ∃ (u : Devm) (m : Mem), Pinned u ∧ m.size = 3168 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 2976 ∧ o = .returned (St u S m G)) := by
  have shift := fork.rules_shifts
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fby rx_log3In (i' := 2976) (sz' := 96) (c := 2268) write rfl rfl size
    (by decide) (by decide) rfl
  fwalk 11
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  suffices next : ∀ {b' : Devm} {z' y' : B256}, Pinned b' →
      Reaches prog s (St b' (Nat.toB256 2732 :: Nat.toB256 2976 :: Nat.toB256 1440 ::
        Nat.toB256 2026 :: z' :: y' :: x :: x :: a :: hp :: c :: t :: e ::
        Nat.toB256 1440 :: v :: h :: S) M (G+3347)) (.callNext 26 t_07ea_c23)
      (fun o => ∃ (u : Devm) (m : Mem), Pinned u ∧ m.size = 3168 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 2976 ∧ o = .returned (St u S m G)) by
    refine next ?_
    unfold Pinned; rw [hash_log]; exact pin
  intro b' z' y' pin'
  obtain ⟨_,⟨m,sz,wm,fm,rfl⟩,key⟩ := eventKeyRun (b := b') (G := G+3079)
    (S := z' :: y' :: x :: x :: a :: hp :: c :: t :: e :: Nat.toB256 1440 :: v :: h :: S)
    (tag := Nat.toB256 2026) fork size wf fp (by wroom)
  fby rx_callRet rfl key
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz (by decide) (by decide) fm (by wroom)
  fwalk 4
  fby rx_log3In (i' := 2976) (sz' := 192) (c := 3036) write rfl rfl sz
    (by decide) (by decide) rfl
  fwalk 8
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,m,?_,sz,wm,fm,rfl⟩
  unfold Pinned; rw [hash_log]; exact pin'

theorem build_events {k q x a hp c t e v h : B256}
    (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 2976) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2976)
    (pin : Pinned b) (room : S.length ≤ 12) (gas : 10000 ≤ G) :
    ∃ (u : Devm) (m : Mem) (g : Nat), Pinned u ∧ m.size = 3168 ∧ Mem.Wf m ∧
      mword m 64 = Nat.toB256 2976 ∧ G ≤ g+10000 ∧
      SFunc.RunExact prog s (St b (k :: q :: x :: a :: hp :: c :: t :: e ::
        Nat.toB256 1440 :: v :: h :: S) M G) (tailAt 306 t_05d7_c19)
        (.returned (St u S m g)) := by
  let g := G-5798
  have pay : G = g+5798 := by unfold g; omega
  suffices reaches : Reaches prog s (St b (k :: q :: x :: a :: hp :: c :: t :: e ::
      Nat.toB256 1440 :: v :: h :: S) M (g+5798)) rowEvents
      (fun o => ∃ (u : Devm) (m : Mem), Pinned u ∧ m.size = 3168 ∧ Mem.Wf m ∧
        mword m 64 = Nat.toB256 2976 ∧ o = .returned (St u S m g)) by
    obtain ⟨_,⟨u,m,pin',sz,wm,fm,rfl⟩,run⟩ := reaches
    refine ⟨u,m,g,pin',sz,wm,fm,by omega,?_⟩
    rw [pay]
    exact run
  fwalk 10
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 7
  fwrite 2976 memsz 2976 fee 7
  fwalk 6
  fwrite 3008 memsz 3008 fee 6
  fwalk 3
  fwrite 3040 memsz 3040 fee 7
  fwalk 3
  fby rx_jump (fs := prog) (j := 23) (g := t_07a8_c23) rfl
  refine eventTail fork write ?_ (by mem_disch) ?_ pin room
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

end Blanc.Lift.Init.Member
