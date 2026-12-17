import FlatV.InitCalls

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (mword)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G pk : Nat} {tag impl : B256} {S : List B256}

/-- `abi.decode(args, (address, bytes32))`: both words, the address checked
to fit in 160 bits. Memory keeps its bytes. -/
theorem decode (abi : Abi M impl pk)
    (run : SFunc.Run prog s (St b (Nat.toB256 128 :: Nat.toB256 192 :: tag :: S) M G)
      t_09c0_c11 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 pk :: impl :: S) m gas ∧ Mem.Wf m ∧ m.data = M.data ∧
      impl.toNat < 2^160 := by
  obtain ⟨wf,fp,atImpl,key⟩ := abi
  have q := run.cut
  ow at q
  obtain ⟨_,step,q⟩ := ric_next q
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at q
  obr q with enough
  ow at q
  obr q with low
  ow at q
  obtain ⟨gas,eq⟩ := ric_ret q
  unfold mword at atImpl key
  onorm at eq low
  simp only [read_snd,read_extend,atImpl,key,List.set] at eq low
  cases eq
  refine ⟨_,gas,rfl,by mem_disch,by simp only [Mem.extend],?_⟩
  have e := congrArg B256.toNat (eqCheck_ne_zero low)
  rw [← toB256_toNat impl,and_eq] at e
  simp only [toNat_toB256'] at e
  rw [show (115792089237316195423570985010149409490600887583844248872173867027569062182911 : Nat) %
    2^256 = 2^160 - 1 by decide,and_low_mask] at e
  have lt := B256.toNat_lt impl
  simp only [Nat.reducePow] at e lt ⊢
  omega

end Blanc.Lift.Init.Member
