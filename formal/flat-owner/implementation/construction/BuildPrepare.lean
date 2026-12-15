import FlatV.BuildWrite
import FlatV.BuildFact
import FlatV.InitPath

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile} {P : Outcome → Prop}

theorem build_prepare (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 832) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 832)
    (fields : Config.ProfileAt M 384 p) (reuse : p.oneTime = false) (bounds : Bounds p pk)
    (empty : ∀ j, words s b j = 0) (pin : Pinned b) (nz : Edit.factHash 0 (profileHash p) ≠ 0)
    (gas : 145000 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → Staged s c p pk 11 → m.size = 1088 → Mem.Wf m →
      mword m 64 = Nat.toB256 1088 → Plan m (profileHash p) pk → G ≤ g + 142000 →
      Reaches prog s (St c (Nat.toB256 858 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: Nat.toB256 452 :: tail p pk) m (g+8))
        (.callNext 13 t_01c4_c9) P) :
    Reaches prog s (St b [Nat.toB256 (profileHash p),Nat.toB256 0,Nat.toB256 pk,Nat.toB256 384,
      Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M G) t_0110_c9 P := by
  refine build_write fork write size wf fp fields reuse bounds.runtime bounds.dependencyRuntime
    bounds.parameters empty pin gas ?_
  intro c m g pin st sz wm fm pl cost
  obtain ⟨m',g',paid,sz',wm',fm',keep,run⟩ :=
    build_fact (G := g-8) (b := c) (tag := Nat.toB256 446)
      (S := Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: Nat.toB256 452 :: tail p pk)
      fork sz wm fm nz (by simp [tail]) (by omega)
  have push := fork.rules_push0
  rw [show g = g-8+8 by omega]
  fby rx_callRet (fs := prog) (j := 12) rfl run
  fpay 14
  unfold tail
  fwalk 3
  exact rest c m' _ pin st sz' wm' fm' (pl.kept (by decide) keep) (by omega)

end Blanc.Lift.Init.Member
