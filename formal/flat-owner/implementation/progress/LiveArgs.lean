import FlatV.LiveArgsLoad
import FlatV.LiveEncode

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {s : Sevm} {b : Devm} {M : Mem} {G key height : Nat} {digest len ptr tag : B256}
    {S : List B256} {P : Outcome → Prop} {p : Profile}

/-- From the verifier helper's entry through the ABI encoder. The actual
wire supplied to the call site is canonical, including padding. -/
theorem args (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2880) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 2880)
    (fields : Config.ProfileAt M 2688 p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (cap : len.toNat ≤ 32768) (depth : height < 2^8) (stack : S.length ≤ 40)
    (gas : 32000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g (endPtr : B256), u.state = b.state → G ≤ g+32000 →
      m.size%32=0 → endPtr.toNat ≤ m.size → m.size ≤ 37000 → Room m 2880 abiSpace →
      endPtr = endOfArgs (Nat.toB256 2916) len →
      wire m endPtr = adapterInputAt p key digest.toNat 0 height (s.data.sliceD ptr.toNat len.toNat 0) →
      Reaches prog s (St u (endPtr :: Nat.toB256 0 :: Nat.toB256 p.adapter :: Nat.toB256 0 ::
        len :: ptr :: Nat.toB256 height :: Nat.toB256 0 :: digest :: Nat.toB256 key ::
        Nat.toB256 2688 :: tag :: S) m g) t_22c8_c40 P) :
    Reaches prog s (St b (len :: ptr :: Nat.toB256 height :: Nat.toB256 0 :: digest ::
      Nat.toB256 key :: Nat.toB256 2688 :: tag :: S) M G) t_227b_c103 P := by
  refine argsPrefix (ptr := ptr) (digest := digest) (key := key) (height := height) (tag := tag)
    fork size fields matchCode adapter dep cap stack (by omega) ?_
  intro u g state cost
  let values := verifierValues len ptr digest height key ++ tag :: S
  obtain ⟨h,fee,aligned,inside,high,run⟩ := encode (b := u) (G := g-107)
    (dep := Nat.toB256 p.dependency) (params := Nat.toB256 p.parameters)
    (key := Nat.toB256 key) (digest := digest) (idx := Nat.toB256 0) (height := Nat.toB256 height)
    (ptr := ptr) (tag := Nat.toB256 8904)
    (S := Nat.toB256 0 :: Nat.toB256 p.adapter :: Nat.toB256 0 :: values)
    fork size cap (by simp only [values,verifierValues,List.cons_append,List.nil_append]; wroom) (by omega)
  have room : Room M 2880 abiSpace := ⟨wf,fp,by decide,by decide⟩
  rw [show g = g-107+107 by omega]
  refine argsCall fork size fp fields stack run ?_
  refine tail _ _ _ _ state (by omega) aligned inside high ?_ rfl (argWire size room fields cap depth)
  exact args_room (n := 0) room cap

end Blanc.Lift.FlatSafeOwner.Live
