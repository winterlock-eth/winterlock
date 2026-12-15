import FlatV.GuardCheck
import Blanc.ExecutionFrameEntry
import Blanc.Lift.Sound
import Blanc.Lift.StaticcallCapability
import Blanc.Lift.CallRestriction
import Blanc.Lift.InvWalkWorld
import OwnerEvm.Walk
import OwnerEvm.Norm

namespace Blanc.Lift.FlatTransactionGuard
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev prog : List SFunc := Cert.prog cert

theorem lifted {s : Sevm} {b d : Devm} (image : s.code = code)
    (run : Exec 0 s b (.ok d)) : SProg.Run prog s b d := by
  have allowed : ∀ f ∈ prog, f.execsSatisfy Xinst.isStaticcall = true :=
    List.all_eq_true.mp (show prog.all (fun f => f.execsSatisfy Xinst.isStaticcall) = true by
      decide +kernel)
  refine (lift_sound_inM_staticcall (allowed := Xinst.isStaticcall)
    (Cert.checkedM_of_check cert_check) ⟨_, _, _, rfl, rfl, rfl, rfl⟩ image ?_
    allowed run).mono StepIn.toRun
  intro x admitted
  cases x <;> simp_all only [Xinst.isStaticcall, Bool.false_eq_true]

private def helpers := [2,3,4,5,6,15,18,19,29,30,31,32,33,34,41,42,43,49,50,59]
private theorem returns : NoHaltSet prog helpers = true := by decide +kernel

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem enter {k : Nat} {f g : SFunc} {r : Seg}
    (mem : k ∈ helpers) (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (tag :: S) M G) (.callNext k f) r) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧ SFunc.RunCut prog s [] D f r := by
  obtain ⟨G', ⟨d,h,c⟩ | ⟨d,h,_⟩⟩ := ric_call lookup run
  · exact ⟨G',d,h,c⟩
  have ok := List.all_eq_true.mp returns k mem
  rw [lookup] at ok
  simp only [Bool.and_eq_true] at ok
  exact (h.not_halted returns ok.1 ok.2 rfl).elim

private theorem readEvidence
    (run : SFunc.Run prog s (St b (Nat.toB256 100 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_0d5d_c41 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 100) :: Nat.toB256 132 :: S) M g ∧
      cdw s 100 < 2^64 ∧ 132 + cdw s 100 ≤ s.data.length := by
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
  have width := cdw_lt s 100
  onorm at eq bound fits
  cases eq
  refine ⟨_,rfl,?_⟩
  simp only [Nat.reducePow] at width ⊢
  omega

def args (s : Sevm) := [Nat.toB256 (cdw s 100),Nat.toB256 132,
  Nat.toB256 (cdw s 36),Nat.toB256 (cdw s 4)]

private theorem decode (offset : cdw s 68 = 96)
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_0e9f_c18 (.returned d)) : ∃ g, d = St b (args s ++ S) M g ∧
      cdw s 100 < 2^64 ∧ 132 + cdw s 100 ≤ s.data.length := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obtain ⟨_,_,slice,p⟩ := enter (k := 41) (by decide) rfl p
  onorm at slice
  rw [offset] at slice
  obtain ⟨_,rfl,h⟩ := readEvidence slice
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  exact ⟨_,rfl,h⟩

def selector := 0xc767819d

/-- On the pinned history-mode image, a successful canonical preview
call reaches the internal check with the supplied profile, stamp and
evidence slice. The returned state continues into the ABI bool wrapper. -/
theorem preview_entry (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (offset : cdw s 68 = 96)
    (run : Exec 0 s b (.ok d)) :
    cdw s 100 < 2^64 ∧ 132 + cdw s 100 ≤ s.data.length ∧
    ∃ g u, SFunc.Run prog s (St b (args s ++ [Nat.toB256 182,Nat.toB256 selector])
      (Mem.empty.write 64 (Nat.toB256 128).toBytes) g) t_03ad_c19 (.returned u) ∧
      SFunc.RunCut prog s [] u t_00b6_c66 (.done (.halted d)) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  rw [show prog[0]? = some t_0000_c0 from rfl] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have q := SFunc.Run.cut h
  simp only [selector,Nat.reducePow] at sel
  ow at q
  obr q with value
  ow at q
  obr q with length
  iterate 2
    ow at q
    obr q with cmp
    swap
    · onorm at cmp
      omega
  iterate 2
    ow at q
    obrto q with cmp
    swap
    · onorm at cmp
      omega
  ow at q
  obrto q with cmp
  · onorm at cmp
    omega
  ow at q
  obtain ⟨_,_,a,q⟩ := enter (k := 18) (by decide) rfl q
  obtain ⟨_,rfl,short,fits⟩ := decode offset a
  ow at q
  obtain ⟨_,_,body,q⟩ := enter (k := 19) (by decide) rfl q
  onorm at body
  rw [sel] at body
  exact ⟨short,fits,_,_,body,q⟩

end Blanc.Lift.FlatTransactionGuard

#print axioms Blanc.Lift.FlatTransactionGuard.cert_check
#print axioms Blanc.Lift.FlatTransactionGuard.lifted
#print axioms Blanc.Lift.FlatTransactionGuard.preview_entry
#eval Blanc.Lift.FlatTransactionGuard.selector
#eval IO.FS.writeBinFile "guard.bin" Blanc.Lift.FlatTransactionGuard.code
