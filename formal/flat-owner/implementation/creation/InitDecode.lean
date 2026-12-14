import Local.Interop
import FlatV.InitStorage
import FlatV.ConfigProfile

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {tag impl : B256}
    {S : List B256} {p : Profile}

structure Abi (M : Mem) (impl : B256) (p : Profile) (pk : Nat) : Prop where
  wf : Mem.Wf M
  free : mword M 64 = Nat.toB256 384
  implementation : mword M 128 = impl
  adapter : mword M 160 = Nat.toB256 p.adapter
  runtime : mword M 192 = Nat.toB256 p.runtime
  dependency : mword M 224 = Nat.toB256 p.dependency
  dependencyRuntime : mword M 256 = Nat.toB256 p.dependencyRuntime
  parameters : mword M 288 = Nat.toB256 p.parameters
  oneTime : mword M 320 = Nat.toB256 (if p.oneTime then 1 else 0)
  key : mword M 352 = Nat.toB256 pk
  adapterWord : p.adapter < 2^256
  dependencyWord : p.dependency < 2^256

private theorem invoke {k : Nat} {f g : SFunc} {dd : B256}
    (lookup : cert.prog[k]? = some g)
    (run : SFunc.RunCut cert.prog s [] (St b (dd :: S) M G) (.callNext k f) (.done (.returned d))) :
    ∃ G' D, SFunc.Run cert.prog s (St b S M G') g (.returned D) ∧
      SFunc.RunCut cert.prog s [] D f (.done (.returned d)) := by
  obtain ⟨_,⟨_,a,p⟩|⟨_,_,h⟩⟩ := ric_call lookup run
  · exact ⟨_,_,a,p⟩
  cases h

private theorem address {i x : Nat} (hi : i < 2^256) (hx : x < 2^256)
    (word : mword M i = Nat.toB256 x)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 i :: tag :: S) M G) t_098b_c10 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 x :: S) (M.extend i 32) gas ∧ x < 2^160 := by
  have q := run.cut
  ow at q
  obrto q with h
  · exact (SFunc.RunCutP.false_of_noOk q (by decide)).elim
  ow at q
  obtain ⟨gas,eq⟩ := ric_ret q
  unfold mword at word
  simp only [toNat_toB256',Nat.mod_eq_of_lt hi,read_snd,word] at h eq
  simp only [Nat.reducePow] at hx
  onorm at h eq
  cases eq
  exact ⟨gas,rfl,by simp only [Nat.reducePow]; omega⟩

private theorem flag {i x : Nat} (hi : i < 2^256) (hx : x < 2^256)
    (word : mword M i = Nat.toB256 x)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 i :: tag :: S) M G) t_09a6_c11 (.returned d)) :
    ∃ gas, d = St b (Nat.toB256 x :: S) (M.extend i 32) gas ∧ x ≤ 1 := by
  have q := run.cut
  ow at q
  obrto q with h
  · exact (SFunc.RunCutP.false_of_noOk q (by decide)).elim
  ow at q
  obtain ⟨gas,eq⟩ := ric_ret q
  unfold mword at word
  simp only [toNat_toB256',Nat.mod_eq_of_lt hi,read_snd,word] at h eq
  simp only [Nat.reducePow] at hx
  onorm at h eq
  cases eq
  exact ⟨gas,rfl,by split_ifs at h <;> omega⟩

theorem decode (abi : Abi M impl p pk)
    (run : SFunc.Run cert.prog s (St b (Nat.toB256 128 :: Nat.toB256 384 :: tag :: S) M G)
      t_09b5_c7 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 pk :: Nat.toB256 384 :: impl :: S) m gas ∧
      Mem.Wf m ∧ mword m 64 = Nat.toB256 576 ∧ FlatSafeOwner.Config.ProfileAt m 384 p ∧
      impl.toNat < 2^160 := by
  obtain ⟨wf,fp,atImpl,adapter,runtime,dep,depRuntime,params,one,key,aw,dw⟩ := abi
  have q := run.cut
  ow at q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at q
  obr q with enough
  ow at q
  obtain ⟨_,_,a,q⟩ := invoke (k := 10) rfl q
  obtain ⟨_,rfl,low⟩ := address (by decide) (B256.toNat_lt impl) (atImpl.trans (toB256_toNat impl).symm) a
  rw [toB256_toNat] at q
  ow at q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at q
  obr q with size
  ow at q
  obr q with free
  ow at q
  unfold mword at fp adapter runtime dep depRuntime params one key
  onorm at q
  simp only [read_snd,read_extend,fp,List.set] at q
  onorm at q
  obtain ⟨_,_,a,q⟩ := invoke (k := 10) rfl q
  obtain ⟨_,rfl,ab⟩ := address (i := 160) (by decide) aw (run := a) (by unfold mword; mem_simp; exact adapter)
  ow at q
  onorm at q
  obtain ⟨_,_,a,q⟩ := invoke (k := 10) rfl q
  obtain ⟨_,rfl,db⟩ := address (i := 224) (by decide) dw (run := a) (by unfold mword; mem_simp; exact dep)
  ow at q
  onorm at q
  obtain ⟨_,_,a,q⟩ := invoke (k := 11) rfl q
  obtain ⟨_,rfl,_⟩ := flag (i := 320) (x := if p.oneTime then 1 else 0)
    (by decide) (by split <;> decide) (run := a) (by unfold mword; mem_simp; exact one)
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,key,runtime,depRuntime,params,List.set] at eq
  cases eq
  refine ⟨_,_,rfl,by mem_disch,?_,⟨by decide,?_,?_,?_,?_,?_,?_,ab,db⟩,low⟩
  all_goals unfold mword; mem_simp

end Blanc.Lift.Init.Member
