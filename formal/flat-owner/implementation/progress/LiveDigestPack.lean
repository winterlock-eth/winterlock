import FlatV.DigestMemory
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
  {dom z body stamp tag : B256} {S : List B256}

private theorem role (stack : S.length ≤ 48) :
    SFunc.RunExact prog s (St b (Nat.toB256 3 :: tag :: S) M (G+34)) t_3568_c151
      (.returned (St b S M G)) := by
  owalk 5
  refine rx_branchTo_succ (g := t_1e94_c38) (by decide) rfl ?_
  owalk 2
  exact rx_ret

private def Packed (b : Devm) (S : List B256) (gas : Nat) (o : Outcome) : Prop :=
  ∃ m : Mem, m.size = 2688 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2496 ∧
    o = .returned (St b (Nat.toB256 2688 :: S) m gas)

private theorem pack (size : M.size = 2496) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 2496) (stack : S.length ≤ 36) :
    Reaches prog s (St b (Nat.toB256 2528 :: body :: stamp :: z :: Nat.toB256 3 :: dom ::
      tag :: S) M (G+183)) t_359d_c150 (Packed b S G) := by
  fwalk 3
  fwrite 2528 memsz 2496 fee 10
  fwalk 6
  fby rx_callRet rfl (role (by wroom))
  fwalk 5
  fwrite 2560 memsz 2560 fee 6
  fwalk 6
  fwrite 2592 memsz 2592 fee 7
  fwalk 4
  fwrite 2624 memsz 2624 fee 6
  fwalk 4
  fwrite 2656 memsz 2656 fee 6
  fwalk 8
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,?_,by mem_disch,?_,rfl⟩
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
    exact fp

private def FinalWord (b : Devm) (S : List B256) (gas : Nat) (o : Outcome) : Prop :=
  ∃ (m : Mem) (word : B256), m.size = 2688 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2688 ∧
    o = .returned (St b (word :: S) m gas)

private theorem finish (size : M.size = 2688) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 2496) (stack : S.length ≤ 32) :
    Reaches prog s (St b (Nat.toB256 2688 :: Nat.toB256 0 :: body :: z :: Nat.toB256 3 ::
      tag :: S) M (G+137)) t_17ba_c139 (FinalWord b S G) := by
  fwalk 2
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 6
  fby rx_mstoreN (i' := 2496) (c := 3) (M' := M.write 2496 (Nat.toB256 160).toBytes)
    rfl size rfl rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := 2688) (c := 3)
    (M' := (M.write 2496 (Nat.toB256 160).toBytes).write 64 (Nat.toB256 2688).toBytes)
    rfl (by rw [Mem.size_write_word_at,size]; rfl) rfl rfl
  fwalk 1
  fby rx_mloadN (i' := 2496) (v := Nat.toB256 160) (n := 2688)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 2528) (sz' := 160) (n := 2688) (c := 60)
    rfl rfl (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    rfl rfl (by wroom)
  fwalk 7
  refine ⟨_,?_,rx_ret⟩
  refine ⟨_,_,?_,by mem_disch,?_,rfl⟩
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp

theorem digestPack (size : M.size = 2496) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 2496) (stack : S.length ≤ 28) :
    ∃ (m : Mem) (word : B256), m.size = 2688 ∧ Mem.Wf m ∧ mword m 64 = Nat.toB256 2688 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 2176 :: z :: Nat.toB256 3 :: dom ::
        Nat.toB256 0 :: body :: z :: Nat.toB256 3 :: tag :: S) M (G+377))
        t_17a1_c139 (.returned (St b (word :: S) m G)) := by
  obtain ⟨_,⟨m,sz,wm,fm,rfl⟩,packed⟩ := pack (s := s) (b := b) (G := G+137)
    (body := body) (z := z) (dom := dom) (stamp := mword M 2208) (tag := Nat.toB256 6074)
    (S := Nat.toB256 0 :: body :: z :: Nat.toB256 3 :: tag :: S) size wf fp (by wroom)
  obtain ⟨_,⟨m',word,sz',wm',fm',rfl⟩,done⟩ := finish (s := s) (b := b) (G := G)
    (body := body) (z := z) (tag := tag) (S := S) sz wm fm (by wroom)
  refine ⟨m',word,sz',wm',fm',?_⟩
  owalk 3
  refine rx_mloadN (i' := 2208) (v := mword M 2208) rfl size (by decide)
    (by decide) rfl (by wroom) ?_
  owalk 2
  refine rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom) ?_
  owalk 10
  exact rx_callRet rfl packed done

end Blanc.Lift.FlatSafeOwner.Live
