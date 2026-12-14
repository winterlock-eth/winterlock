import FlatV.LivePresence
import FlatV.BuildWalk
import FlatV.AbiPayload

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G key height : Nat} {digest len ptr tag : B256}
    {S : List B256} {P : Outcome → Prop} {p : Profile}

def verifierValues (len ptr digest : B256) (height key : Nat) : List B256 :=
  [len,ptr,Nat.toB256 height,Nat.toB256 0,digest,Nat.toB256 key,Nat.toB256 2688]

def argMemory (s : Sevm) (M : Mem) (p : Profile) (key : Nat) (digest : B256)
    (height : Nat) (ptr len : B256) :=
  encodeArgs s M (Nat.toB256 2916) (Nat.toB256 p.dependency) (Nat.toB256 p.parameters)
    (Nat.toB256 key) digest (Nat.toB256 0) (Nat.toB256 height) ptr len

theorem argWire (size : M.size = 2880) (space : Room M 2880 abiSpace)
    (fields : Config.ProfileAt M 2688 p) (cap : len.toNat ≤ 32768) (depth : height < 2^8) :
    wire (argMemory s M p key digest height ptr len) (endOfArgs (Nat.toB256 2916) len) =
      adapterInputAt p key digest.toNat 0 height (s.data.sliceD ptr.toNat len.toNat 0) := by
  have ra : (adapterAt M (Nat.toB256 2688)).2 = M := by
    unfold adapterAt
    exact Mem.read_snd_eq_self (by rw [size]; decide)
  have rd : (depAt M (Nat.toB256 2688)).2 = M := by
    unfold depAt; rw [ra]
    exact Mem.read_snd_eq_self (by rw [size]; decide)
  have rp : (paramsAt M (Nat.toB256 2688)).2 = M := by
    unfold paramsAt; rw [rd]
    exact Mem.read_snd_eq_self (by rw [size]; decide)
  have rf : (M.read 64 32).2 = M := Mem.read_snd_eq_self (by rw [size]; decide)
  have de : (depAt M (Nat.toB256 2688)).1.toB256 = Nat.toB256 p.dependency := by
    unfold depAt; rw [ra]; exact fields.dependency
  have pa : (paramsAt M (Nat.toB256 2688)).1.toB256 = Nat.toB256 p.parameters := by
    unfold paramsAt; rw [rd]; exact fields.parameters
  have h := payload_bytes (s := s) (ptr := ptr) (idx := 0) (key := key) (digest := digest)
    space cap de pa fields.dependencyBound (by decide) depth
  simp only [payload,rp,rf,space.free,de,pa] at h
  exact h

theorem argsPrefix (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2880) (fields : Config.ProfileAt M 2688 p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (cap : len.toNat ≤ 32768) (stack : S.length ≤ 40) (gas : 11200 ≤ G)
    (tail : ∀ (u : Devm) g, u.state = b.state → G ≤ g+11200 →
      Reaches prog s (St u (Nat.toB256 0 :: (verifierValues len ptr digest height key ++ tag :: S))
        M g) t_229e_c40 P) :
    Reaches prog s (St b (verifierValues len ptr digest height key ++ tag :: S) M G) t_227b_c103 P := by
  have push := fork.rules_push0
  let values := verifierValues len ptr digest height key ++ tag :: S
  obtain ⟨u,g,st,left,run⟩ := presence_if (tag := Nat.toB256 8848)
    (S := Nat.toB256 0 :: values) (G := G-47)
    fork size (by decide) (by decide) (by decide) fields matchCode adapter dep
    (by simp only [values,verifierValues,List.cons_append,List.nil_append]; wroom) (by omega)
  obtain ⟨o,q,done⟩ := tail u (g-21) st (by omega)
  refine ⟨o,q,?_⟩
  rw [show G = G-47+47 by omega]
  simp only [verifierValues,List.cons_append,List.nil_append]
  owalk 4
  refine rx_gt (v := 0) ?_ (by wroom) ?_
  · rw [← toB256_toNat len]
    have := B256.toNat_lt len
    onorm
    omega
  owalk 2
  refine rx_btz rfl ?_
  owalk 4
  refine rx_callRet rfl run ?_
  rw [show g = g-21+21 by omega]
  simp only [values,verifierValues,List.cons_append,List.nil_append]
  owalk 5
  refine rx_bs ?_ done
  decide

theorem argsCall {g : Nat} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 2880) (fp : mword M 64 = Nat.toB256 2880)
    (fields : Config.ProfileAt M 2688 p) (stack : S.length ≤ 40)
    (run : SFunc.RunExact prog s (St b (Nat.toB256 2916 :: len :: ptr :: Nat.toB256 height ::
        Nat.toB256 0 :: digest :: Nat.toB256 key :: Nat.toB256 p.parameters ::
        Nat.toB256 p.dependency :: Nat.toB256 8904 :: Nat.toB256 0 :: Nat.toB256 p.adapter ::
        Nat.toB256 0 :: (verifierValues len ptr digest height key ++ tag :: S)) M G) t_371b_c107
      (.returned (St b (endOfArgs (Nat.toB256 2916) len :: Nat.toB256 0 :: Nat.toB256 p.adapter ::
        Nat.toB256 0 :: (verifierValues len ptr digest height key ++ tag :: S))
        (argMemory s M p key digest height ptr len) g)))
    (tail : Reaches prog s (St b (endOfArgs (Nat.toB256 2916) len :: Nat.toB256 0 ::
      Nat.toB256 p.adapter :: Nat.toB256 0 :: (verifierValues len ptr digest height key ++ tag :: S))
      (argMemory s M p key digest height ptr len) g) t_22c8_c40 P) :
    Reaches prog s (St b (Nat.toB256 0 :: (verifierValues len ptr digest height key ++ tag :: S))
      M (G+107)) t_229e_c40 P := by
  have push := fork.rules_push0
  obtain ⟨o,q,done⟩ := tail
  refine ⟨o,q,?_⟩
  simp only [verifierValues,List.cons_append,List.nil_append]
  owalk 2
  refine rx_mloadN (v := Nat.toB256 p.adapter) (i' := 2688) rfl size (by decide) (by decide)
    fields.adapter (by wroom) ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 p.dependency) (i' := 2752) rfl size (by decide) (by decide)
    fields.dependency (by wroom) ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.parameters) (i' := 2816) rfl size (by decide) (by decide)
    fields.parameters (by wroom) ?_
  owalk 1
  refine rx_mloadN (v := Nat.toB256 2880) (i' := 64) rfl size (by decide) (by decide)
    fp (by wroom) ?_
  owalk 20
  exact rx_callRet rfl run done

end Blanc.Lift.FlatSafeOwner.Live
