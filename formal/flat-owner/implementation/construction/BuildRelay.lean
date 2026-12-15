import FlatV.BuildAdvance
import FlatV.BuildRegister
import FlatV.BuildLocate
import FlatV.BuildFields
import FlatV.BuildMeta

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct stamp)
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile} {P : Outcome → Prop}

theorem build_relay (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1632) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1632)
    (key : Edit.MemoryKey M 1440 (initialFields (profileHash p) pk))
    (before : Staged s b p pk 8) (dis : Distinct s p pk) (pin : Pinned b)
    (nz : stamp s p pk ≠ 0) (room : S.length ≤ 12) (gas : 300000 ≤ G)
    (rest : ∀ u (m : Mem) g k a, Pinned u → m.size = 2976 → Mem.Wf m → mword m 64 = Nat.toB256 2976 →
      G ≤ g+292000 → Reaches prog s (St u (k :: Nat.toB256 2848 :: Nat.toB256 (stamp s p pk) ::
        a :: Nat.toB256 2112 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) m g) rowEvents P) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S) M G) t_04e0_c17 P := by
  have push := fork.rules_push0
  obtain ⟨u,m,g,cost,sz,wm,fm,_,pin',head,epoch,count,plan,run⟩ :=
    build_advance (G := G-23) (tag := Nat.toB256 1259)
      (S := Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 1440 :: Nat.toB256 0 :: tag :: S)
      fork write size wf fp key before dis pin (by wroom) (by omega)
  rw [show G = G-23+23 by omega]
  fwalk 6
  fby rx_callRet (fs := prog) (j := 18) rfl run
  refine build_register fork sz wm fm head epoch count plan pin' nz ?_ (by omega) ?_
  · omega
  intro c m g x y pin sz wm fm cost
  refine build_locate fork sz wm fm pin (by wroom) (by omega) ?_
  intro c m g k pin sz wm fm cost
  refine build_fields fork write sz pin (by wroom) (by omega) ?_
  intro c g pin cost
  refine build_meta fork write sz pin (by wroom) (by omega) ?_
  intro c g pin cost
  exact rest c m g k y pin sz wm fm (by omega)

end Blanc.Lift.Init.Member
