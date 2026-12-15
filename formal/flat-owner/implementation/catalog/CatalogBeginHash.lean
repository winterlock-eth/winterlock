import FlatV.CatalogBeginEncode

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256}
    {S : List B256}

private theorem finish {limit : Nat} (gas : limit ≤ G+3000) (size : M.size = 1408)
    (fp : mword M 64 = Nat.toB256 1408) :
    Reaches prog s (St b (tag :: S) M (G+8)) .ret
      (fun o => ∃ (d : Devm), o = .returned d ∧ limit ≤ d.gasLeft+3000 ∧
        d.memory.size = 1408 ∧ mword d.memory 64 = Nat.toB256 1408) :=
  ⟨_,⟨St b S M G,rfl,gas,size,fp⟩,rx_ret⟩

theorem hash (fork : CoveredFork s.benvStat.fork)
    (room : Room M 1152 (256+1152)) (size : M.size = 1152)
    (profile : Config.ProfileAt M 960 (Config.proposed s))
    (stack : S.length ≤ 20) (gas : 3000 ≤ G) :
    ∃ (m : Mem) (g : Nat), G ≤ g+3000 ∧ m.size = 1408 ∧ Room m 1408 1152 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 960 :: tag :: S) M G) t_1408_c136
        (.returned (St b (Nat.toB256 (Config.targetId s) :: S) m g)) := by
  suffices Reaches prog s (St b (Nat.toB256 960 :: tag :: S) M G) t_1408_c136
      (fun o => ∃ (d : Devm), o = .returned d ∧ G ≤ d.gasLeft+3000 ∧
        d.memory.size = 1408 ∧ mword d.memory 64 = Nat.toB256 1408) by
    obtain ⟨_,⟨d,rfl,cost,sz,fp⟩,run⟩ := this
    obtain ⟨m,g,rfl,_,rm⟩ := Config.hash (u := 1152) fork room profile
      (_root_.Blanc.Lift.Init.Member.erase_exact run)
    exact ⟨m,g,cost,sz,⟨rm.wf,fp,by decide,by decide⟩,run⟩
  have push := fork.rules_push0
  obtain ⟨_,⟨m,g,rfl,cost,sz,wf,fp⟩,run⟩ := encode (b := b) (s := s) (G := G-44)
    (fmt := Nat.toB256 0x7f7a00e7ae5a6c99296db107e69aa9e54d4d531f2b58190337ceb99b5278bf3f)
    (tag := Nat.toB256 5180) (S := Nat.toB256 0 :: Nat.toB256 960 :: tag :: S)
    size room.wf room.free (by wroom) (by omega)
  rw [show G = G-44+44 by omega]
  fwalk 5
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) room.free (by wroom)
  fwalk 7
  fby rx_callRet rfl run
  fpay 300
  fwalk 2
  fby rx_mloadN (i' := 64) rfl sz (by decide) (by decide) fp (by wroom)
  fwalk 6
  fby rx_mstoreN (i' := 1152) (c := 3) rfl sz rfl rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := 1408) (c := 3) rfl
    (by simp only [Mem.size_write_word_at,sz]; decide) rfl rfl
  fwalk 1
  fby rx_mloadN (i' := 1152) (v := Nat.toB256 224) (n := 1408) rfl
    (by simp only [Mem.size_write_word_at,sz]; decide) (by decide) (by decide)
    (by rw [read_write_disj (by mem_disch) (.inr (by rw [B256.length_toBytes]; decide))]
        exact (congrArg Bytes.toB256 (read_write_self (by mem_disch) (B256.length_toBytes _).symm)).trans
          (B256.toB256_toBytes _)) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 1184) (sz' := 224) (n := 1408) (c := 72) rfl rfl
    (by simp only [Mem.size_write_word_at,sz]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 5
  refine finish (by omega) ?_ ?_
  · simp only [Mem.size_write_word_at,sz]; decide
  · unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Live.Catalog
