import FlatV.BuildState
import FlatV.InitRowFields

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {P : Outcome → Prop}

theorem build_locate {x y a c t e : B256}
    (fork : CoveredFork s.benvStat.fork) (size : M.size = 2848)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2848) (pin : Pinned b)
    (room : S.length ≤ 14) (gas : 3000 ≤ G)
    (rest : ∀ u (m : Mem) g k, Pinned u → m.size = 2976 → Mem.Wf m → mword m 64 = Nat.toB256 2976 →
      G ≤ g+3000 → Reaches prog s (St u (k :: Nat.toB256 1440 :: k :: Nat.toB256 2848 ::
        x :: a :: Nat.toB256 2112 :: c :: t :: e :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: S) m g)
        keyWrites P) :
    Reaches prog s (St b (x :: y :: a :: Nat.toB256 2112 :: c :: t :: e :: Nat.toB256 0 ::
      Nat.toB256 1440 :: Nat.toB256 0 :: S) M G) t_05da_c19 P := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  fpay 120
  fwalk 4
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 2848 fee 3
  fwalk 3
  fwrite 2848 memsz 2848 fee 6
  fwalk 4
  fwrite 2880 memsz 2880 fee 7
  fwalk 5
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 400
  fwalk 2
  fby rx_exp rfl (by wroom)
  fwalk 15
  fwrite 2912 memsz 2912 fee 6
  fwalk 5
  fread 2144 memsz 2944
  fwalk 7
  fwrite 2944 memsz 2944 fee 6
  fwalk 17
  fwrite 0 memsz 2976 fee 3
  fwalk 4
  fwrite 32 memsz 2976 fee 3
  fwalk 3
  fby rx_keccakN (i' := 0) (sz' := 64) (n := 2976) (c := 42) rfl rfl
    (by simp only [Mem.size_write_word_at,size]; decide) (by decide) (by decide) rfl rfl (by wroom)
  fwalk 3
  fread 2848 memsz 2976
  fwalk 3
  mem_simp
  refine rest _ _ _ _ ?_ ?_ (by mem_disch) ?_ (by omega)
  · unfold Pinned; rw [hash_load]; exact pin
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword; mem_simp; decide

end Blanc.Lift.Init.Member
