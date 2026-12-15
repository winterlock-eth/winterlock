import FlatV.BuildRegisterLink
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : Sevm} {b : Devm} {M : Mem} {G domain digest authority : Nat}
    {tag : B256} {S : List B256} {P : Outcome → Prop}

local macro "word_read" : tactic => `(tactic|
  simp (disch := mem_disch) only [read_write_word,read_write_disj,Nat.reduceAdd,toB256_toU8_be])

theorem build_register_context (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2368) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2368)
    (head : mword M 2112 = Nat.toB256 digest) (epoch : mword M 2144 = Nat.toB256 0)
    (count : mword M 2176 = Nat.toB256 1)
    (nz : Edit.bindHash 0 (Edit.contextHash domain 0 digest 0 1) authority 0 ≠ 0)
    (room : S.length ≤ 16) (gas : 730 ≤ G)
    (rest : ∀ (m : Mem) g x y, m.size = 2848 → Mem.Wf m → mword m 64 = Nat.toB256 2848 →
      G ≤ g+730 → Reaches prog s (St b
        (Nat.toB256 (Edit.bindHash 0 (Edit.contextHash domain 0 digest 0 1) authority 0) ::
          x :: y :: Nat.toB256 2112 :: Nat.toB256 0 :: Nat.toB256 authority ::
          Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) m g) t_05da_c19 P) :
    Reaches prog s (St b (Nat.toB256 domain :: Nat.toB256 0 :: Nat.toB256 2112 ::
      Nat.toB256 0 :: Nat.toB256 authority :: Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 ::
      Nat.toB256 0 :: tag :: S) M G) t_0554_c19 P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 730
  rename_i g charge
  fwalk 3
  fby rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 2368) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 7
  fby rx_mstoreN (i' := 2400) (n := 2368) (c := 10) rfl size rfl rfl
  fwalk 10
  onorm
  fby rx_mstoreN (i' := 2432) (n := 2432) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 1
  fby rx_mloadN (i' := 2112) (v := Nat.toB256 digest) (n := 2464) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by word_read; exact head) (by wroom)
  fwalk 3
  fby rx_mstoreN (i' := 2464) (n := 2464) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 3
  fby rx_mloadN (i' := 2144) (v := Nat.toB256 0) (n := 2496) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by word_read; exact epoch) (by wroom)
  fwalk 11
  onorm
  fby rx_mstoreN (i' := 2496) (n := 2496) (c := 7)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 3
  fby rx_mloadN (i' := 2176) (v := Nat.toB256 1) (n := 2528) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by word_read; exact count) (by wroom)
  fwalk 4
  onorm
  fby rx_mstoreN (i' := 2528) (n := 2528) (c := 6)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 3
  fby rx_mloadN (i' := 64) (v := Nat.toB256 2368) (n := 2560) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by word_read; exact fp) (by wroom)
  fwalk 6
  onorm
  fby rx_mstoreN (i' := 2368) (n := 2560) (c := 3)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 2
  fby rx_mstoreN (i' := 64) (n := 2560) (c := 3)
    rfl (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl
  fwalk 1
  fby rx_mloadN (i' := 2368) (v := Nat.toB256 160) (n := 2560) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by word_read; rfl) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 2400) (sz' := 160) (n := 2560) (c := 60)
    (v := Nat.toB256 (Edit.contextHash domain 0 digest 0 1)) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl
    (by simp (disch := mem_disch) only [keccak_eq,read160,read_write_word,read_write_disj,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,Edit.contextHash]) (by wroom)
  refine build_register_link (G := g) (ctx := Edit.contextHash domain 0 digest 0 1) fork (by simp only [Mem.size_write_word_at,size]; decide)
    (by mem_disch) (by unfold mword; word_read) nz room ?_
  exact fun m x y sz wf fp => rest m g x y sz wf fp charge.le

end Blanc.Lift.Init.Member
