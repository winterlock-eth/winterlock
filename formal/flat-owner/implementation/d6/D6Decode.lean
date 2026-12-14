import FlatV.D6Lift

namespace Blanc.Lift.D6Profile
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

def decoders : List Nat := (List.range 22).filter (· ≥ 2)
private theorem returns : NoHaltSet prog decoders = true := by decide +kernel

theorem enter {s : Sevm} {b : Devm} {S : List B256} {M : Mem} {G k : Nat}
    {dd : B256} {f g : SFunc} {r : Seg} (mem : k ∈ decoders) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  have ok := List.all_eq_true.mp returns k mem
  rw [lookup] at ok
  simp only [Bool.and_eq_true] at ok
  exact (h.not_halted returns ok.1 ok.2 rfl).elim

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem readHeight {pos : B256}
    (run : SFunc.Run prog s (St b (pos :: tag :: S) M G) t_026d_c20 (.returned d)) :
    ∃ g, d = St b (Sevm.dataWord s pos :: S) M g := by
  have p := run.cut
  ow at p
  obr p with h
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem readProof {atPos size : B256}
    (run : SFunc.Run prog s (St b (atPos :: size :: tag :: S) M G) t_0282_c21 (.returned d)) :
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

def args (s : Sevm) := [Nat.toB256 (cdw s 228), Nat.toB256 260,
  Nat.toB256 (cdw s 164), Nat.toB256 (cdw s 132), Nat.toB256 (cdw s 100),
  Nat.toB256 (cdw s 68), Nat.toB256 (cdw s 36), Nat.toB256 (cdw s 4)]

private theorem decode (pos : cdw s 196 = 224)
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_02c7_c11 (.returned d)) : ∃ g, d = St b (args s ++ S) M g := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with address
  ow at p
  obr p with index
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 20) (by decide) rfl p
  obtain ⟨_,rfl⟩ := readHeight a
  ow at p
  obr p with size
  ow at p
  obtain ⟨_,_,slice,p⟩ := enter (k := 21) (by decide) rfl p
  obtain ⟨_,rfl⟩ := readProof slice
  onorm at p
  rw [pos] at p
  -- Normalize the six stack updates before the final permutation.
  change SFunc.RunCut prog s [] (St b
    (Nat.toB256 (cdw s 228) :: Nat.toB256 260 :: Nat.toB256 224 ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (cdw s 164) :: Nat.toB256 (cdw s 132) ::
      Nat.toB256 (cdw s 100) :: Nat.toB256 (cdw s 68) :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S)
      M _) t_0367_c11 _ at p
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl⟩


theorem decoded (pos : cdw s 196 = 224)
    (p : SFunc.RunCut prog s [] (St b S M G) t_0038_c22 (.done (.halted d))) :
    ∃ g u, SFunc.Run prog s (St b (args s ++ Nat.toB256 75 :: S) M g) t_0081_c12 (.returned u) ∧
      SFunc.RunCut prog s [] u t_004b_c22 (.done (.halted d)) := by
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 11) (by decide) rfl p
  obtain ⟨_,rfl⟩ := decode pos a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 12) (by decide) rfl p
  exact ⟨_,_,a,p⟩

end Blanc.Lift.D6Profile
