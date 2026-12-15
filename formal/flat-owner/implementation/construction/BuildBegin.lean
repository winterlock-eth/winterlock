import FlatV.BuildAdmit
import FlatV.BuildEra
import FlatV.BuildKey

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
open _root_.Blanc.Lift.FlatSafeOwner.Init (Distinct)
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {tag : B256}
    {S : List B256} {p : Profile} {P : Outcome → Prop}

theorem build_begin (fork : CoveredFork s.benvStat.fork) (write : s.isStatic = false)
    (size : M.size = 1088) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 1088)
    (plan : Plan M (profileHash p) pk) (stored : Staged s b p pk 11) (dis : Distinct s p pk)
    (pin : Pinned b) (room : S.length ≤ 6) (gas : 90000 ≤ G)
    (rest : ∀ c (m : Mem) g, Pinned c → Staged s c p pk 8 → m.size = 1632 →
      Mem.Wf m → mword m 64 = Nat.toB256 1632 →
      Edit.MemoryKey m 1440 (initialFields (profileHash p) pk) → G ≤ g+86000 →
      Reaches prog s (St c (Nat.toB256 1440 :: Nat.toB256 0 :: Nat.toB256 1241 ::
        Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) m g) t_04d0_c16 P) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 (Edit.factHash 0 (profileHash p)) ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 832 :: tag :: S) M G) t_035a_c13 P := by
  refine build_era fork write size wf fp plan stored dis pin (by omega) (by omega) ?_
  intro c m g pin st sz wm fm pl cost
  refine build_admit fork write sz wm fm pl st dis pin (by omega) (by omega) ?_
  intro c m g pin st sz wm fm pl cost
  refine build_key fork sz wm fm pl (by wroom) (by omega) ?_
  intro m g sz wm fm key cost
  exact rest c m g pin st sz wm fm key (by omega)

end Blanc.Lift.Init.Member
