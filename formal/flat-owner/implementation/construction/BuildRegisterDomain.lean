import FlatV.BuildState
import FlatV.InitDomain

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G plan : Nat}
    {S : List B256} {P : Outcome → Prop}

theorem build_register_domain (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2208) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2208)
    (slot : words s b 1 = plan) (pin : Pinned b) (room : S.length ≤ 24) (gas : 2344 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → m.size = 2368 → Mem.Wf m → mword m 64 = Nat.toB256 2368 →
      Keeps M m 2208 → G ≤ g+2344 → Reaches prog s (St c
        (Nat.toB256 (domainWord s plan) :: Nat.toB256 0 :: Nat.toB256 2112 :: S) m g) t_0554_c19 P) :
    Reaches prog s (St b (Nat.toB256 2112 :: Nat.toB256 0 :: S) M G) t_04eb_c17 P := by
  have chain := rules_chainid fork
  have push := fork.rules_push0
  fpay 14
  fwalk 6
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  onorm
  change sto b s.currentTarget 1 = plan at slot
  rw [slot]
  fpay 230
  fwalk 2
  fby rx_mloadN (M := M) (i' := 64) (v := Nat.toB256 2208) rfl size (by decide)
    (by decide) fp (by wroom)
  fwalk 4
  onorm
  fwrite 2240 memsz 2208 fee 9
  fwalk 7
  onorm
  fwrite 2272 memsz 2272 fee 7
  fwalk 4
  onorm
  fwrite 2304 memsz 2304 fee 6
  fwalk 6
  onorm
  fwrite 2336 memsz 2336 fee 6
  fwalk 5
  fby rx_mloadN (i' := 64) (v := Nat.toB256 2208) (n := 2368) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; exact fp) (by wroom)
  fwalk 6
  onorm
  fwrite 2208 memsz 2368 fee 3
  fwalk 2
  fwrite 64 memsz 2368 fee 3
  fwalk 1
  fby rx_mloadN (i' := 2208) (v := Nat.toB256 128) (n := 2368) rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide)
    (by mem_simp; rfl) (by wroom)
  fwalk 3
  fby rx_keccakN (i' := 2240) (sz' := 128) (n := 2368) (c := 54)
    (v := Nat.toB256 (domainWord s plan)) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl
    (by simp (disch := mem_disch) only [keccak_eq,read128,read_write_word,read_write_disj,
      Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,domainWord]) (by wroom)
  fwalk 3
  fby rx_jump (j := 19) (g := t_0554_c19) rfl
  refine rest _ _ _ ?_ (by simp only [Mem.size_write_word_at,size]; decide) (by mem_disch)
    (by unfold mword; mem_simp) ?_ (by omega)
  · unfold Pinned; rw [hash_load]; exact pin
  intro i lo hi
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
