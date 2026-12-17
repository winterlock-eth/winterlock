import FlatV.RowEra
import FlatV.ExtCopy

/-! `_genesisMaterial()` in FlatSafeOwner: the 32 bytes after the 45-byte proxy
when the member's own code is 77 bytes long, zero otherwise. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The member's own code: the code at the address the implementation runs for. -/
def selfCode (s : Sevm) (b : Devm) : ByteArray := b.getCode (Nat.toB256 (ownerOf s)).toAdr

/-- `_genesisMaterial()`. -/
def genesisMaterial (s : Sevm) (b : Devm) : Nat :=
  if (selfCode s b).size % 2^256 = 77 then
    ((selfCode s b).sliceD 45 32 (Linst.toUInt8 .stop)).toB256.toNat
  else 0

theorem code_warm (b : Devm) (a x : Adr) :
    (temporalAccountAccessBase b a).getCode x = b.getCode x := by
  unfold Devm.getCode Devm.getAcct
  rw [temporalAccountAccessBase_state]

theorem genesisMaterialRun (fork : CoveredFork s.benvStat.fork) (wf : Mem.Wf M)
    (run : SFunc.Run prog s (St b (tag :: S) M G) t_13e9_c142 (.returned d)) :
    ∃ a m g, a.state = b.state ∧ Scratch M m ∧
      d = St a (Nat.toB256 (genesisMaterial s b) :: S) m g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_extcodesize fork step
  ow at p
  obrto p with h
  · ow at p
    obtain ⟨_,step,p⟩ := ric_next p
    obtain ⟨_,rfl⟩ := ri_extcodecopy fork step
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    simp only [code_warm] at eq
    cases eq
    have len := ByteArray.length_sliceD (b.getCode (Nat.toB256 (ownerOf s)).toAdr) 45 32 (Linst.toUInt8 .stop)
    have wf' : Mem.Wf (M.write 0 (ByteArray.sliceD (b.getCode (Nat.toB256 (ownerOf s)).toAdr) 45 32
      (Linst.toUInt8 .stop))) := by mem_disch
    refine ⟨_,_,gas,by simp only [temporalAccountAccessBase_state],⟨by mem_disch,?_⟩,St.congrStack ?_⟩
    · intro i lo
      unfold mword
      rw [read_snd, read_extend, read_write_disj wf (Or.inr (by omega))]
    · simp only [List.set]
      rw [read_write_self wf len.symm]
      unfold genesisMaterial selfCode
      rw [ite_eq_left (by omega), toB256_toNat]
  · ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    onorm at h eq
    cases eq
    refine ⟨_,_,gas,by simp only [temporalAccountAccessBase_state],Scratch.refl wf,St.congrStack ?_⟩
    try simp only [List.set]
    unfold genesisMaterial selfCode
    rw [ite_eq_right (by omega)]

end Blanc.Lift.FlatSafeOwner
