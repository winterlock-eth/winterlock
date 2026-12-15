import FlatV.BuildState
import FlatV.InitStart

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile} {P : Outcome → Prop}

theorem build_plan (size : M.size = 832) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 832)
    (gas : 200 ≤ G)
    (rest : ∀ (m : Mem) g, m.size = 960 → Mem.Wf m →
      mword m 64 = Nat.toB256 960 → Plan m (profileHash p) pk → G ≤ g + 200 →
      Reaches prog s (St b
        (Nat.toB256 767 :: Nat.toB256 (profileHash p) :: Nat.toB256 0 :: Nat.toB256 446 ::
         Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: Nat.toB256 452 :: tail p pk) m g)
        (.callNext 12 t_01be_c9) P) :
    Reaches prog s (St b
      [Nat.toB256 1, Nat.toB256 96, Nat.toB256 64, Nat.toB256 32, Nat.toB256 128, Nat.toB256 0,
       Nat.toB256 (profileHash p), Nat.toB256 0, Nat.toB256 pk, Nat.toB256 384,
       Nat.toB256 pk, Nat.toB256 384, FlatProxy.implementation] M G)
      (tailAt 114 t_0110_c9) P := by
  fpay 200
  fwalk 1
  fby rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom)
  fwalk 4
  fwrite 64 memsz 832 fee 3
  fwalk 1
  fwrite 832 memsz 832 fee 6
  fwalk 5
  fwrite 864 memsz 864 fee 6
  fwalk 4
  fwrite 896 memsz 896 fee 6
  fwalk 4
  fwrite 928 memsz 928 fee 6
  fwalk 11
  onorm
  refine rest _ _ ?_ (by mem_disch) ?_ ?_ (by omega)
  · simp only [Mem.size_write_word_at,size]; decide
  · unfold mword
    mem_simp
  constructor <;> unfold mword <;> mem_simp
end Blanc.Lift.Init.Member
