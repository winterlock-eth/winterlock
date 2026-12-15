import FlatV.LivePresence
import FlatV.BuildWalk
import FlatV.AbiPayload

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage Forward
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G key height f idx : Nat} {digest len ptr tag : B256}
    {S : List B256} {P : Outcome → Prop} {p : Profile}

def verifierValues (len ptr digest : B256) (height key f idx : Nat) : List B256 :=
  [len,ptr,Nat.toB256 height,Nat.toB256 idx,digest,Nat.toB256 key,Nat.toB256 f]

def argMemory (s : Sevm) (M : Mem) (p : Profile) (key : Nat) (digest : B256)
    (height f idx : Nat) (ptr len : B256) :=
  encodeArgs s M (Nat.toB256 (f+192+36)) (Nat.toB256 p.dependency) (Nat.toB256 p.parameters)
    (Nat.toB256 key) digest (Nat.toB256 idx) (Nat.toB256 height) ptr len

theorem argWire (hi : f+192 ≤ 50000) (size : f+192 ≤ M.size) (aligned : M.size%32=0)
    (space : Room M (f+192) abiSpace)
    (fields : Config.ProfileAt M f p) (cap : len.toNat ≤ 32768) (index : idx < 2^64) (depth : height < 2^8) :
    wire (argMemory s M p key digest height f idx ptr len) (endOfArgs (Nat.toB256 (f+192+36)) len) =
      adapterInputAt p key digest.toNat idx height (s.data.sliceD ptr.toNat len.toNat 0) := by
  have low := fields.lo
  have a : (Nat.toB256 f).toNat = f := by onorm
  have d : (Nat.toB256 f + Nat.toB256 64).toNat = f+64 := by onorm
  have c : (Nat.toB256 f + Nat.toB256 128).toNat = f+128 := by onorm
  have ra : (adapterAt M (Nat.toB256 f)).2 = M := by
    unfold adapterAt
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by omega))
  have rd : (depAt M (Nat.toB256 f)).2 = M := by
    unfold depAt; rw [ra]
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by omega))
  have rp : (paramsAt M (Nat.toB256 f)).2 = M := by
    unfold paramsAt; rw [rd]
    exact Mem.read_snd_eq_self (memExtSize_of_le aligned (by omega))
  have rf : (M.read 64 32).2 = M := Mem.read_snd_eq_self (memExtSize_of_le aligned (by omega))
  have de : (depAt M (Nat.toB256 f)).1.toB256 = Nat.toB256 p.dependency := by
    unfold depAt; rw [ra,d]; exact fields.dependency
  have pa : (paramsAt M (Nat.toB256 f)).1.toB256 = Nat.toB256 p.parameters := by
    unfold paramsAt; rw [rd,c]; exact fields.parameters
  have h := payload_bytes (s := s) (ptr := ptr) (idx := idx) (key := key) (digest := digest)
    space cap de pa fields.dependencyBound index depth
  simp only [payload,rp,rf,space.free,de,pa,add_eq,Nat.add_comm 36 (f+192)] at h
  exact h

theorem argsPrefix (fork : CoveredFork s.benvStat.fork)
    (size : f+192 ≤ M.size) (aligned : M.size%32=0) (fits : M.size < 2^256)
    (fields : Config.ProfileAt M f p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (cap : len.toNat ≤ 32768) (stack : S.length ≤ 40) (gas : 11200 ≤ G)
    (tail : ∀ (u : Devm) g, u.state = b.state → G ≤ g+11200 →
      Reaches prog s (St u (Nat.toB256 0 :: (verifierValues len ptr digest height key f idx ++ tag :: S))
        M g) t_23a3_c41 P) :
    Reaches prog s (St b (verifierValues len ptr digest height key f idx ++ tag :: S) M G) t_2380_c104 P := by
  have push := fork.rules_push0
  let values := verifierValues len ptr digest height key f idx ++ tag :: S
  obtain ⟨u,g,st,left,run⟩ := presence_if (tag := Nat.toB256 9109)
    (S := Nat.toB256 0 :: values) (G := G-47)
    fork rfl aligned size fits fields matchCode adapter dep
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
    (hi : f+192 ≤ 50000) (size : f+192 ≤ M.size) (aligned : M.size%32=0)
    (fp : mword M 64 = Nat.toB256 (f+192))
    (fields : Config.ProfileAt M f p) (stack : S.length ≤ 40)
    (run : SFunc.RunExact prog s (St b (Nat.toB256 (f+192+36) :: len :: ptr :: Nat.toB256 height ::
        Nat.toB256 idx :: digest :: Nat.toB256 key :: Nat.toB256 p.parameters ::
        Nat.toB256 p.dependency :: Nat.toB256 9165 :: Nat.toB256 0 :: Nat.toB256 p.adapter ::
        Nat.toB256 0 :: (verifierValues len ptr digest height key f idx ++ tag :: S)) M G) t_3888_c108
      (.returned (St b (endOfArgs (Nat.toB256 (f+192+36)) len :: Nat.toB256 0 :: Nat.toB256 p.adapter ::
        Nat.toB256 0 :: (verifierValues len ptr digest height key f idx ++ tag :: S))
        (argMemory s M p key digest height f idx ptr len) g)))
    (tail : Reaches prog s (St b (endOfArgs (Nat.toB256 (f+192+36)) len :: Nat.toB256 0 ::
      Nat.toB256 p.adapter :: Nat.toB256 0 :: (verifierValues len ptr digest height key f idx ++ tag :: S))
      (argMemory s M p key digest height f idx ptr len) g) t_23cd_c41 P) :
    Reaches prog s (St b (Nat.toB256 0 :: (verifierValues len ptr digest height key f idx ++ tag :: S))
      M (G+107)) t_23a3_c41 P := by
  have push := fork.rules_push0
  obtain ⟨o,q,done⟩ := tail
  refine ⟨o,q,?_⟩
  simp only [verifierValues,List.cons_append,List.nil_append]
  have low := fields.lo
  owalk 2
  refine rx_mloadN (v := Nat.toB256 p.adapter) (i' := f) (by onorm) rfl aligned (by omega)
    fields.adapter (by wroom) ?_
  owalk 4
  refine rx_mloadN (v := Nat.toB256 p.dependency) (i' := f+64) (by onorm) rfl aligned (by omega)
    fields.dependency (by wroom) ?_
  owalk 3
  refine rx_mloadN (v := Nat.toB256 p.parameters) (i' := f+128) (by onorm) rfl aligned (by omega)
    fields.parameters (by wroom) ?_
  owalk 1
  refine rx_mloadN (v := Nat.toB256 (f+192)) (i' := 64) rfl rfl aligned (by omega)
    fp (by wroom) ?_
  owalk 19
  rw [show Bytes.toB256 [36] + Nat.toB256 (f+192) = Nat.toB256 (f+192+36) by
    change Nat.toB256 36 + Nat.toB256 (f+192) = _
    rw [add_eq,Nat.add_comm 36 (f+192)]]
  ostep
  exact rx_callRet rfl run done

end Blanc.Lift.FlatSafeOwner.Live
