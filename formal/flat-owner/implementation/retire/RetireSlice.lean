import FlatV.RetireCalls
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def slicePos (s : Sevm) := 4 + cdw s 68
def proofLen (s : Sevm) := Nat.toB256 (cdw s (slicePos s % 2^256))
def proofPtr (s : Sevm) := Nat.toB256 (slicePos s + 32)
def proofBytes (s : Sevm) := s.data.sliceD (proofPtr s).toNat (proofLen s).toNat 0

theorem readSlice {atPos size : B256}
    (run : SFunc.Run prog s (St b (atPos :: size :: tag :: S) M G) t_28b1_c116 (.returned d)) :
    ∃ g, d = St b (Sevm.dataWord s atPos :: (atPos + Nat.toB256 32) :: S) M g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obr p with fits
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

end Blanc.Lift.FlatSafeOwner
