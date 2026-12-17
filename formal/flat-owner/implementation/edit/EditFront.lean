import FlatV.EditCalls
import FlatV.RetireDecode

/-! The selector dispatch of
`edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)`,
its argument decoding (entry 86) and the call into the function body (entry 87). -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector : Nat := 0xf61a85ee

/-- Offset 292 points to the possession slice. The dynamic offsets in the call need
not be canonical. -/
def sliceWord (s : Sevm) (field : Nat) := 4 + cdw s field
def sliceLen (s : Sevm) (field : Nat) := Nat.toB256 (cdw s (sliceWord s field % 2^256))
def slicePtr (s : Sevm) (field : Nat) := Nat.toB256 (sliceWord s field + 32)

/-- The `Signed{uint64 deadline; bytes proof}` grant starts at `4 + cdw 260`: its deadline
word, then the proof's offset relative to that start. -/
def grantPos (s : Sevm) := sliceWord s 260
def grantDeadline (s : Sevm) := cdw s (grantPos s % 2^256)
def grantAt (s : Sevm) := grantPos s + cdw s ((grantPos s + 32) % 2^256)
def grantLen (s : Sevm) := Nat.toB256 (cdw s (grantAt s % 2^256))
def grantPtr (s : Sevm) := Nat.toB256 (grantAt s + 32)

/-- The proof slice checked for each role: 0 is the grant, 1 the possession proof. -/
def proofLenOf (s : Sevm) (role : Nat) := if role = 0 then grantLen s else sliceLen s 292
def proofPtrOf (s : Sevm) (role : Nat) := if role = 0 then grantPtr s else slicePtr s 292

/-- The compiler's decoder for a top-level `bytes` argument (entry 167). -/
theorem readBytes {field : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 (sliceWord s field) :: Nat.toB256 s.data.length :: tag :: S)
        M G) t_3c6f_c167 (.returned d)) :
    ∃ g, d = St b (sliceLen s field :: slicePtr s field :: S) M g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obrto p with fits
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  exact ⟨_,rfl⟩

/-- Entry 167's checks: the length is below `2^64`, so a slice whose offset word is below `2^64`
does not wrap around the word size. -/
theorem readBytes_span {field : Nat} (small : cdw s field < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (sliceWord s field) :: Nat.toB256 s.data.length :: tag :: S)
        M G) t_3c6f_c167 (.returned d)) :
    (slicePtr s field).toNat + (sliceLen s field).toNat < 2^256 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obr p with bound
  ow at p
  obrto p with fits
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  onorm at bound
  clear p enough fits run
  unfold slicePtr sliceLen
  rw [toNat_toB256', toNat_toB256']
  unfold sliceWord at bound ⊢
  have := cdw_lt s ((4 + cdw s field) % 2^256)
  simp only [Nat.reducePow] at bound this ⊢
  omega

theorem arguments
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G)
      t_42fa_c86 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: S) M g ∧ cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧
      cdw s 260 < 2^64 ∧ cdw s 292 < 2^64 ∧ (slicePtr s 292).toNat + (sliceLen s 292).toNat < 2^256 := by
  have p := run.cut
  ow at p
  oslt at p
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h2⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 161) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structSix a
  ow at p
  obr p with off1
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 166) (by decide) rfl p
  obtain ⟨_,rfl⟩ := structTwo a
  ow at p
  obr p with off2
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 167) (by decide) rfl p
  have b292 := cdw_lt s 292
  onorm at a off2
  simp only [Nat.reducePow] at b292 off2
  have pspan := readBytes_span (field := 292) (by omega) a
  obtain ⟨_,rfl⟩ := readBytes (field := 292) a
  ow at p
  obtain ⟨_,_,a,p⟩ := enter (k := 160) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h3⟩ := arg128 a
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  have b260 := cdw_lt s 260
  onorm at off1 hd
  simp only [Nat.reducePow] at b260 off1 h1 h2 h3
  cases hd
  refine ⟨_,St.congrStack ?_,h1,h2,h3,by simp only [Nat.reducePow]; omega,by simp only [Nat.reducePow]; omega⟩
  simp only [List.set, grantPos, sliceWord]

theorem dispatchFull {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.state = b.state ∧ d.state = raw.state ∧ b'.logs = b.logs ∧ d.logs = raw.logs ∧
      b'.error = b.error ∧ b'.output = b.output ∧ d.error = raw.error ∧ d.output = raw.output ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧ cdw s 260 < 2^64 ∧ cdw s 292 < 2^64 ∧
      (slicePtr s 292).toNat + (sliceLen s 292).toNat < 2^256 ∧ (∀ n, 128+n < 2^256 → Room M 128 n) ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 324) ::
        sliceLen s 292 :: slicePtr s 292 :: Nat.toB256 (grantPos s) :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_108a_c87 (.returned raw) := by
  obtain ⟨f,hf,h⟩ := lifted image run
  have hf0 : prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at h
  have p := SFunc.Run.cut h
  clear h
  have hc := cdw_lt s 0
  simp only [selector,Nat.reducePow] at hc sel
  ow at p
  obr p with hv
  ow at p
  obr p with length
  iterate 3
    ow at p
    rcases ric_branch p with ⟨bad,_,p⟩ | ⟨bad,_,p⟩
    all_goals try (onorm at bad; omega)
  iterate 3
    ow at p
    obrto p with other
    swap
    · onorm at other
      omega
  ow at p
  obrto p with first
  · onorm at first
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 86) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,h3,h4,h5,h6⟩ := arguments dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := call (k := 87) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h1,h2,h3,h4,h5,h6,?_,main⟩
  intro n bound
  refine ⟨by mem_disch,?_,by decide,bound⟩
  mem_simp

theorem dispatch {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.state = b.state ∧ d.state = raw.state ∧ cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧
      cdw s 260 < 2^64 ∧ cdw s 292 < 2^64 ∧
      (∀ n, 128+n < 2^256 → Room M 128 n) ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 324) ::
        sliceLen s 292 :: slicePtr s 292 :: Nat.toB256 (grantPos s) :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_108a_c87 (.returned raw) := by
  obtain ⟨_,_,_,_,_,_,init,final,_,_,_,_,_,_,hs,ht,hsur,h4,h5,_,start,body⟩ := dispatchFull image fresh sel run
  exact ⟨_,_,_,_,_,_,init,final,hs,ht,hsur,h4,h5,start,body⟩

end Blanc.Lift.FlatSafeOwner.Edit
