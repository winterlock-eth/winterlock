import FlatV.LiveArgsLoad
import FlatV.LiveEncode

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {s : Sevm} {b : Devm} {M : Mem} {G key height f idx : Nat} {digest len ptr tag : B256}
    {S : List B256} {P : Outcome → Prop} {p : Profile}

/-- From the verifier helper's entry through the ABI encoder. The actual
wire supplied to the call site is canonical, including padding. -/
theorem args (fork : CoveredFork s.benvStat.fork)
    (low : 128 ≤ f) (hi : f+192 ≤ 50000) (size : f+192 ≤ M.size)
    (upper : M.size ≤ f+192+31) (aligned : M.size%32=0) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 (f+192))
    (fields : Config.ProfileAt M f p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (cap : len.toNat ≤ 32768) (index : idx < 2^64) (depth : height < 2^8) (stack : S.length ≤ 40)
    (gas : 34000 ≤ G)
    (tail : ∀ (u : Devm) (m : Mem) g (endPtr : B256), u.state = b.state → G ≤ g+34000 →
      m.size%32=0 → endPtr.toNat ≤ m.size → m.size ≤ f+192+33200 →
      m.size ≤ endPtr.toNat+63 → Room m (f+192) abiSpace →
      endPtr = endOfArgs (Nat.toB256 (f+192+36)) len →
      wire m endPtr = adapterInputAt p key digest.toNat idx height (s.data.sliceD ptr.toNat len.toNat 0) →
      Reaches prog s (St u (endPtr :: Nat.toB256 0 :: Nat.toB256 p.adapter :: Nat.toB256 0 ::
        len :: ptr :: Nat.toB256 height :: Nat.toB256 idx :: digest :: Nat.toB256 key ::
        Nat.toB256 f :: tag :: S) m g) t_22c8_c40 P) :
    Reaches prog s (St b (len :: ptr :: Nat.toB256 height :: Nat.toB256 idx :: digest ::
      Nat.toB256 key :: Nat.toB256 f :: tag :: S) M G) t_227b_c103 P := by
  refine argsPrefix (idx := idx) (ptr := ptr) (digest := digest) (key := key) (height := height) (tag := tag)
    fork size aligned (by omega) fields matchCode adapter dep cap stack (by omega) ?_
  intro u g state cost
  let values := verifierValues len ptr digest height key f idx ++ tag :: S
  obtain ⟨h,fee,al,inside,high,near,run⟩ := encode (f := f+192) (b := u) (G := g-107)
    (dep := Nat.toB256 p.dependency) (params := Nat.toB256 p.parameters)
    (key := Nat.toB256 key) (digest := digest) (idx := Nat.toB256 idx) (height := Nat.toB256 height)
    (ptr := ptr) (tag := Nat.toB256 8904)
    (S := Nat.toB256 0 :: Nat.toB256 p.adapter :: Nat.toB256 0 :: values)
    fork (by omega) hi size upper aligned cap
    (by simp only [values,verifierValues,List.cons_append,List.nil_append]; wroom) (by omega)
  have room : Room M (f+192) abiSpace := ⟨wf,fp,by omega,by unfold abiSpace; omega⟩
  rw [show g = g-107+107 by omega]
  refine argsCall fork hi size aligned fp fields stack run ?_
  refine tail _ _ _ _ state (by omega) al inside high near ?_ rfl
    (argWire hi size aligned room fields cap index depth)
  exact args_room (n := 0) room cap

end Blanc.Lift.FlatSafeOwner.Live
