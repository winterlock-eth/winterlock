import FlatV.BuildRegisterHash

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {s : Sevm} {b : Devm} {M : Mem} {G domain digest authority : Nat}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

private theorem consume {jump : B256} {ctx : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2656) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2656)
    (head : mword M 2560 = Nat.toB256 ctx)
    (auth : mword M 2592 = Nat.toB256 authority) (extra : mword M 2624 = Nat.toB256 0)
    (nz : Edit.bindHash 0 ctx authority 0 ≠ 0) (room : S.length ≤ 32)
    (rest : ∀ (m : Mem), m.size = 2848 → Mem.Wf m → mword m 64 = Nat.toB256 2848 →
      Reaches prog s (St b (Nat.toB256 (Edit.bindHash 0 ctx authority 0) :: S) m G) t_05da_c19 P) :
    Reaches prog s (St b (jump :: Nat.toB256 2560 :: Nat.toB256 0 :: tag :: S) M (G+330))
      (.callNext 22 t_05da_c19) P := by
  obtain ⟨m,sz,well,free,call⟩ :=
    build_register_hash (b := b) (G := G) (tag := tag) fork size wf fp head auth extra nz room
  obtain ⟨o,q,done⟩ := rest m sz well free
  exact ⟨o,q,rx_callRet rfl call done⟩

theorem build_register_link {ctx : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2560) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2560)
    (nz : Edit.bindHash 0 ctx authority 0 ≠ 0) (room : S.length ≤ 16)
    (rest : ∀ (m : Mem) x y, m.size = 2848 → Mem.Wf m → mword m 64 = Nat.toB256 2848 →
      Reaches prog s (St b (Nat.toB256 (Edit.bindHash 0 ctx authority 0) ::
          x :: y :: Nat.toB256 2112 :: Nat.toB256 0 :: Nat.toB256 authority ::
          Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) m G) t_05da_c19 P) :
    Reaches prog s (St b (Nat.toB256 ctx :: Nat.toB256 0 :: Nat.toB256 2112 ::
      Nat.toB256 0 :: Nat.toB256 authority :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 ::
      Nat.toB256 0 :: tag :: S) M (G+433)) (tailAt 74 t_0554_c19) P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fwalk 6
  fby rx_mloadN (i' := 64) (v := Nat.toB256 2560) (n := 2560) rfl
    size (by decide) (by decide)
    fp (by wroom)
  fwalk 4
  fwrite 64 memsz 2560 fee 3
  fwalk 3
  fwrite 2560 memsz 2560 fee 6
  fwalk 4
  fwrite 2592 memsz 2592 fee 7
  fwalk 4
  fwrite 2624 memsz 2624 fee 6
  fwalk 6
  onorm
  refine consume (G := G) (ctx := ctx) (authority := authority) fork (by simp only [Mem.size_write_word_at,size]; decide)
    (by mem_disch) ?_ ?_ ?_ ?_ nz (by wroom) ?_
  · unfold mword; mem_simp
  · unfold mword; mem_simp
  · unfold mword; mem_simp
  · unfold mword; mem_simp
  exact fun m sz wf fp => rest m _ _ sz wf fp

end Blanc.Lift.Init.Member
