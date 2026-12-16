import FlatV.RetireGate

/-! Calldata width checks used by the compiled enrollment helper `_valid`:
`Key calldata` fields are read through the ABI decoders for uint8 (entry 145,
check 182), address (144, check 181) and uint64 (88, check 163). -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- A call inside a run that returns: the callee returned too (a halt inside
it would halt the caller). -/
theorem callRet {k : Nat} {f g : SFunc} {dd : B256} (lookup : prog[k]? = some g)
    (run : SFunc.RunCut prog s [] (St b (dd :: S) M G) (.callNext k f) (.done (.returned d))) :
    ∃ G' D, SFunc.Run prog s (St b S M G') g (.returned D) ∧
      SFunc.RunCut prog s [] D f (.done (.returned d)) := by
  obtain ⟨G', ⟨D,h,c⟩ | ⟨_,_,h⟩⟩ := ric_call lookup run
  · exact ⟨G',D,h,c⟩
  · cases h

theorem arg8 {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f3c_c182 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (a % 2^256)) :: S) M g ∧ cdw s (a % 2^256) < 2^8 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (a % 2^256)
  have h := eqCheck_ne_zero h
  onorm at h eq
  cases eq
  simp only [Nat.reducePow] at bound h ⊢
  have e := toB256_eq_of_lt bound (by omega) h
  exact ⟨g,rfl,by omega⟩

theorem arg160 {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3f19_c181 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (a % 2^256)) :: S) M g ∧ cdw s (a % 2^256) < 2^160 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (a % 2^256)
  have h := eqCheck_ne_zero h
  onorm at h eq
  cases eq
  simp only [Nat.reducePow] at bound h ⊢
  have e := toB256_eq_of_lt bound (by omega) h
  exact ⟨g,rfl,by omega⟩

private theorem arg64' {a : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 a :: tag :: S) M G) t_3fbf_c163 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (a % 2^256)) :: S) M g ∧ cdw s (a % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  have bound := cdw_lt s (a % 2^256)
  have h := eqCheck_ne_zero h
  onorm at h eq
  cases eq
  simp only [Nat.reducePow] at bound h ⊢
  have e := toB256_eq_of_lt bound (by omega) h
  exact ⟨g,rfl,by omega⟩

variable {off : Nat} {last : B256}

/-- `abi.decode` of a uint8 field (entry 145): the word at `off`, below 2^8. -/
theorem enrollmentArg8
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_47d2_c145 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^8 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := callRet rfl p
  obtain ⟨_,rfl,size⟩ := arg8 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,size⟩

/-- `abi.decode` of an address field (entry 144): the word at `off`, below 2^160. -/
theorem enrollmentArg160
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4a43_c144 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^160 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := callRet rfl p
  obtain ⟨_,rfl,size⟩ := arg160 a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,size⟩

/-- `abi.decode` of a uint64 field (entry 88): the word at `off`, below 2^64. -/
theorem enrollmentArg64
    (run : SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M G) t_4210_c88 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M g ∧ cdw s (off % 2^256) < 2^64 := by
  have p := run.cut
  ow at p
  obtain ⟨_, step, p⟩ := ric_next p
  obtain ⟨_, _, rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := callRet rfl p
  obtain ⟨_,rfl,size⟩ := arg64' a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl,size⟩

/-- A caller that returns continues with the decoded word on its stack. -/
theorem enrollmentRead {k bits : Nat} {f g : SFunc} {dd : B256}
    (lookup : prog[k]? = some g)
    (decode : ∀ {gas : Nat} {after : Devm},
      SFunc.Run prog s (St b (Nat.toB256 off :: last :: tag :: S) M gas) g (.returned after) →
      ∃ gas', after = St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M gas' ∧ cdw s (off % 2^256) < 2^bits)
    (p : SFunc.RunCut prog s [] (St b (dd :: Nat.toB256 off :: last :: tag :: S) M G)
      (.callNext k f) (.done (.returned d))) :
    ∃ gas', SFunc.RunCut prog s [] (St b (Nat.toB256 (cdw s (off % 2^256)) :: S) M gas') f
      (.done (.returned d)) ∧ cdw s (off % 2^256) < 2^bits := by
  obtain ⟨_,_,a,p⟩ := callRet lookup p
  obtain ⟨_,rfl,size⟩ := decode a
  exact ⟨_,p,size⟩

end Blanc.Lift.FlatSafeOwner
