import FlatV.BuildFront
import FlatV.LiveCode

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}
  {x y z u v : B256} {S : List B256} {f : SFunc}

private def Emits (s : Sevm) (d : Devm) (f : SFunc) (g : Nat) : Prop :=
  ∃ raw, SFunc.RunExact prog s d f (.halted raw) ∧ raw.gasLeft = g

private theorem back {d d' : Devm} {f' : SFunc} {g : Nat}
    (step : ∀ raw, SFunc.RunExact prog s d' f' (.halted raw) →
      SFunc.RunExact prog s d f (.halted raw))
    (p : Emits s d' f' g) : Emits s d f g :=
  let ⟨raw,h,e⟩ := p
  ⟨raw,step _ h,e⟩

private theorem appendWord {i a : B256} {g at' n c sz : Nat}
    (off : i.toNat = at') (size : M.size = n) (wf : Mem.Wf M)
    (fp : mword M 64 = Nat.toB256 17952)
    (out : 96 ≤ at')
    (cost : 3 + (calculateMemoryGasCost (memExtSize n at' 32) - calculateMemoryGasCost n) = c)
    (grown : memExtSize n at' 32 = sz) (div : n % 32 = 0)
    (p : ∀ m : Mem, m.size = sz → Mem.Wf m → mword m 64 = Nat.toB256 17952 →
      Emits s (St b S m G) f g) :
    Emits s (St b (i :: a :: S) M (G+c)) (.next (.reg .mstore) f) g := by
  refine back (fun _ h => rx_mstoreN off size cost rfl h) ?_
  refine p _ ?_ (wf.write _ _) ?_
  · rw [Mem.size_write_of_size size div (B256.length_toBytes a), grown]
  · unfold mword
    rw [read_write_disj wf (.inl out)]
    exact fp

private theorem proxy (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 17952) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 17952) :
    Emits s (St b [u,v,FlatProxy.implementation] M (G+177)) t_021b_c9 G := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  refine back (fun _ h => by
    owalk 2
    refine rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom) ?_
    owalk 6
    exact h) ?_
  refine appendWord (at' := 17984) (c := 14) (sz := 18016) rfl size wf fp
    (by decide) rfl rfl rfl ?_
  intro m1 size1 wf1 fp1
  refine back (fun _ h => by
    owalk 5
    refine rx_not rfl (by wroom) ?_
    owalk 8
    exact h) ?_
  refine appendWord (at' := 17994) (c := 8) (sz := 18048) rfl size1 wf1 fp1
    (by decide) rfl rfl rfl ?_
  intro m2 size2 wf2 fp2
  refine back (fun _ h => by owalk 6; exact h) ?_
  refine appendWord (at' := 18014) (c := 3) (sz := 18048) rfl size2 wf2 fp2
    (by decide) rfl rfl rfl ?_
  intro m3 size3 wf3 fp3
  refine back (fun _ h => by
    owalk 5
    refine rx_mloadN (i' := 64) rfl size3 (by decide) (by decide) fp3 (by wroom) ?_
    owalk 6
    refine rx_mstoreN (i' := 17952) (c := 3) (M' := m3.write 17952 (Nat.toB256 45).toBytes)
      rfl size3 rfl rfl ?_
    owalk 2
    exact h) ?_
  have size4 : (m3.write 17952 (Nat.toB256 45).toBytes).size = 18048 := by
    rw [Mem.size_write_word_at,size3]; rfl
  refine back (fun _ h => by
    refine rx_mstoreN (i' := 64) (c := 3) rfl size4 rfl rfl ?_
    owalk 3
    exact h) ?_
  have size5 : ((m3.write 17952 (Nat.toB256 45).toBytes).write 64
      (Bytes.toB256 [77] + Nat.toB256 17952).toBytes).size = 18048 := by
    rw [Mem.size_write_word_at,size4]; rfl
  refine back (fun _ h => by
    refine rx_mloadN (i' := 17952) (v := Nat.toB256 45) rfl size5
      (by decide) (by decide) ?_ (by wroom) ?_
    · rw [read_write_disj (wf3.write _ _) (.inr (by rw [B256.length_toBytes]; decide)),
        read_write_word wf3,toB256_toU8_be]
    owalk 3
    exact h) ?_
  refine ⟨_,rx_return ?_ rfl,rfl⟩
  rw [St.extCost_eq size5]
  rfl

private theorem runtimeLength : FlatSafeOwner.code.data.toList.length = 14772 := by
  rw [Array.length_toList]
  exact FlatSafeOwner.code_size

private theorem runtimeWindow {p : Flat.Storage.Profile} {pk : Nat}
    (image : s.code = creation (args p pk)) :
    s.code.sliceD 3189 14772 Linst.stop.toUInt8 = FlatSafeOwner.code.data.toList := by
  have baseLen : code.data.toList.length = 3189 := by decide +kernel
  have eq := middle code.data.toList FlatSafeOwner.code.data.toList (args p pk)
  rw [baseLen,runtimeLength] at eq
  rw [image,ByteArray.sliceD_eq]
  simp only [creation,ByteArray.toList_eq_toList_data]
  simp only [List.append_assoc] at eq ⊢
  exact eq

private theorem hashGuard {runtime : Bytes} (lenR : runtime.length = 14772) (fork : CoveredFork s.benvStat.fork)
    (pinned : extHash b FlatProxy.implementation.toAdr = Bytes.keccak runtime)
    (size : M.size = 3328) (wf : Mem.Wf M) :
    Emits s (St b [Nat.toB256 17940,Nat.toB256 3136,u,v,FlatProxy.implementation]
      (M.write 3168 runtime)
      (G+193+temporalAccountAccessCost b FlatProxy.implementation.toAdr+2886))
      t_01d7_c9 G := by
  have shift := fork.rules_shifts
  let m := M.write 3168 runtime
  have wf0 : Mem.Wf m := wf.write _ _
  have size0 : m.size = 17952 := by
    unfold m
    rw [Mem.size_write_of_size size (by decide) lenR]; rfl
  let m1 := m.write 3136 (Nat.toB256 14772).toBytes
  have wf1 : Mem.Wf m1 := wf0.write _ _
  have size1 : m1.size = 17952 := by
    unfold m1
    rw [Mem.size_write_word_at,size0]; rfl
  let m2 := m1.write 64 (Nat.toB256 17952).toBytes
  have wf2 : Mem.Wf m2 := wf1.write _ _
  have size2 : m2.size = 17952 := by
    unfold m2
    rw [Mem.size_write_word_at,size1]; rfl
  have fp2 : mword m2 64 = Nat.toB256 17952 := by
    unfold mword m2
    rw [read_write_word wf1,toB256_toU8_be]
  have len : mword m2 3136 = Nat.toB256 14772 := by
    unfold mword m2 m1
    rw [read_write_disj wf1 (.inr (by rw [B256.length_toBytes]; decide)),
      read_write_word wf0,toB256_toU8_be]
  have bytes : (m2.read 3168 14772).1 = runtime := by
    unfold m2 m1 m
    rw [read_write_disj wf1 (.inr (by rw [B256.length_toBytes]; decide)),
      read_write_disj wf0 (.inr (by rw [B256.length_toBytes])),
      read_write_self wf lenR.symm]
  refine back (fun _ h => by
    refine rx_dest ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_add (by wroom) ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_sub (by wroom) ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_mstoreN (i' := 3136) (c := 3) (M' := m1) rfl size0 rfl rfl ?_
    ostep
    refine rx_not rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_add (by wroom) ?_
    refine rx_and rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_mstoreN (i' := 64) (c := 3) (M' := m2) rfl size1 rfl rfl ?_
    refine rx_pop ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_mloadN (i' := 3136) rfl size2 (by decide) (by decide) len (by wroom) ?_
    refine rx_swap rfl ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_add (by wroom) ?_
    exact h) ?_
  refine back (fun _ h => by
    refine rx_keccakN (i' := 3168) (sz' := 14772) (c := 2802) rfl rfl size2
      (by decide) (by decide) rfl (congrArg Bytes.keccak bytes) (by wroom) ?_
    refine rx_dup rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_shl rfl shift (by wroom) ?_
    refine rx_sub (by wroom) ?_
    refine rx_and rfl (by wroom) ?_
    exact h) ?_
  refine back (fun _ h => by
    refine Live.rx_extcodehash (x := FlatProxy.implementation) fork (by wroom) ?_
    rw [pinned]
    refine rx_eq rfl (by wroom) ?_
    refine rx_push rfl (by wroom) ?_
    refine rx_bs ?_ h
    simp [B256.eqCheck]; decide) ?_
  exact proxy fork size2 wf2 fp2

private theorem build_copy {runtime : Bytes} (window : s.code.sliceD 3189 14772 Linst.stop.toUInt8 = runtime)
    (size : M.size = 3328) :
    SFunc.RunExact prog s (St b [Nat.toB256 3168,Nat.toB256 471,Nat.toB256 3136,
      u,v,FlatProxy.implementation] M (G+3380)) t_0a1a_c14
      (.returned (St b [Nat.toB256 17940,Nat.toB256 3136,u,v,FlatProxy.implementation]
        (M.write 3168 runtime) G)) := by
  owalk 5
  refine rx_codecopy (c := 3353) (M' := M.write 3168 runtime) ?_
    (congrArg (M.write 3168) window) ?_
  · rw [St.extCost_eq size]; rfl
  owalk 2
  exact rx_ret

theorem build_return {p : Flat.Storage.Profile} {pk : Nat}
    (image : s.code = creation (args p pk)) (fork : CoveredFork s.benvStat.fork)
    (pinned : extHash b FlatProxy.implementation.toAdr = Bytes.keccak FlatSafeOwner.code.data.toList)
    (size : M.size = 3328) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 3136)
    (gas : 20000 ≤ G) :
    ∃ raw, SFunc.RunExact prog s (St b [x,y,z,u,v,FlatProxy.implementation] M G)
      t_01c4_c9 (.halted raw) ∧ G - 20000 ≤ raw.gasLeft := by
  let c := temporalAccountAccessCost b FlatProxy.implementation.toAdr
  have cold : c ≤ 2600 := by
    unfold c temporalAccountAccessCost
    split <;> decide
  let g := G - (6498+c)
  have pay : G = g + 193 + c + 2886 + 3380 + 39 := by unfold g; omega
  have left : G - 20000 ≤ g := by unfold g; omega
  obtain ⟨raw,h,done⟩ := hashGuard (G := g) (u := u) (v := v) runtimeLength fork pinned size wf
  refine ⟨raw,?_,by rw [done]; exact left⟩
  rw [pay]
  owalk 5
  refine rx_mloadN (i' := 64) rfl size (by decide) (by decide) fp (by wroom) ?_
  owalk 6
  exact rx_callRet rfl (build_copy (runtimeWindow image) size) h

end Blanc.Lift.Init.Member
