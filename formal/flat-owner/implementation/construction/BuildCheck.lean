import FlatV.BuildPresence
import FlatV.BuildWalk

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {G pk : Nat} {p : Profile} {P : Outcome → Prop}

def primary (pk : Nat) :=
  [Nat.toB256 pk,Nat.toB256 384,Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation]

theorem build_check (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fields : Config.ProfileAt M 384 p)
    (reuse : p.oneTime = false) (key : pk ≠ 0) (bound : pk < 2^256)
    (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (gas : 11100 ≤ G)
    (tail : ∀ u g, u.state = b.state → g ≥ G-11100 →
      Reaches prog s (St u (primary pk) M g) t_006d_c2 P) :
    Reaches prog s (St b [Nat.toB256 pk,Nat.toB256 384,FlatProxy.implementation] M G) t_002e_c0 P := by
  have one := fields.oneTime
  simp only [reuse,Bool.false_eq_true,↓reduceIte] at one
  have nz : Nat.toB256 pk ≠ 0 := by
    rwa [Ne,toB256_eq_zero_iff,Nat.mod_eq_of_lt bound]
  obtain ⟨u,g,st,left,run⟩ := build_presence (G := G-54) (S := primary pk)
    (tag := Nat.toB256 68) fork size fields matchCode adapter dep (by simp [primary]) (by omega)
  have reserve := Nat.sub_le_sub_right left 46
  rw [Nat.sub_sub,Nat.sub_sub] at reserve
  obtain ⟨o,q,done⟩ := tail u (g-46) st reserve
  refine ⟨o,q,?_⟩
  rw [show G = G-54+54 by clear done run; omega]
  owalk 6
  refine rx_mloadN (i' := 544) (v := Nat.toB256 0) rfl size (by decide) (by decide)
    one (by wroom) ?_
  owalk 2
  refine rx_btz rfl ?_
  owalk 4
  refine rx_callRet rfl run ?_
  rw [show g = g-46+46 by clear done run; omega]
  unfold primary
  owalk 5
  refine rx_btz (by decide) ?_
  owalk 6
  refine rx_bs ?_ done
  exact fun z => nz (eqCheck_ne_zero (eqCheck_eq_zero z))

end Blanc.Lift.Init.Member
