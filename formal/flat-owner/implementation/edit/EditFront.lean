import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def selector : Nat := 0x9d37f7b0

/-- Offsets 260 and 292 point to the grant and possession slices respectively.
The dynamic offsets in the call need not be canonical. -/
def sliceWord (s : Sevm) (field : Nat) := 4 + cdw s field
def sliceLen (s : Sevm) (field : Nat) := Nat.toB256 (cdw s (sliceWord s field % 2^256))
def slicePtr (s : Sevm) (field : Nat) := Nat.toB256 (sliceWord s field + 32)

theorem tuple {x last : B256}
    (run : SFunc.Run prog s (St b (x :: last :: tag :: S) M G) t_29fb_c120 (.returned d)) :
    ∃ g, d = St b (x :: S) M g := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem arguments
    (run : SFunc.Run prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_2f5b_c64 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: S) M g ∧ cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 := by
  have p := run.cut
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,_,rfl⟩ := ri_slt step
  ow at p
  obr p with enough
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h1⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h2⟩ := arg128 a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 120) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl⟩ := tuple a
  iterate 2
    ow at p
    obr p with size
    ow at p
    obtain ⟨_,_,slice,p⟩ := call (k := 118) (by decide) rfl p
    onorm at slice
    obtain ⟨_,rfl⟩ := readSlice slice
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 116) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl,h3⟩ := arg128 a
  ow at p
  obtain ⟨_,hd⟩ := ric_ret p
  cases hd
  exact ⟨_,rfl,h1,h2,h3⟩

theorem dispatchFull {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.getStor = b.getStor ∧ d.getStor = raw.getStor ∧ b'.logs = b.logs ∧ d.logs = raw.logs ∧
      b'.error = b.error ∧ b'.output = b.output ∧ d.error = raw.error ∧ d.output = raw.output ∧
      cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧
      (∀ n, 128+n < 2^256 → Room M 128 n) ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 324) ::
        sliceLen s 292 :: slicePtr s 292 :: sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0d96_c65 (.returned raw) := by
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
  iterate 2
    ow at p
    rcases ric_branch p with ⟨_,_,p⟩ | ⟨bad,_,p⟩
    swap
    · onorm at bad
      omega
  ow at p
  rcases ric_branch p with ⟨first,_,p⟩ | ⟨_,_,p⟩
  · onorm at first
    omega
  ow at p
  obrto p with previous
  swap
  · onorm at previous
    omega
  ow at p
  obrto p with second
  · onorm at second
    omega
  ow at p
  obtain ⟨_,_,dec,p⟩ := call (k := 64) (by decide) rfl p
  onorm at dec
  obtain ⟨_,rfl,h1,h2,h3⟩ := arguments dec
  ow at p
  obtain ⟨g,raw,main,p⟩ := call (k := 65) (by decide) rfl p
  obtain ⟨_,p⟩ := ric_dest p
  have r := ric_stop p
  cases r
  refine ⟨_,g,_,_,_,raw,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,h1,h2,h3,?_,main⟩
  intro n bound
  refine ⟨by mem_disch,?_,by decide,bound⟩
  mem_simp

theorem dispatch {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : Exec.FreshEntry s b)
    (sel : cdw s 0 / 2^224 = selector) (run : Exec 0 s b (.ok d)) :
    ∃ b' g M t rest raw,
      b'.getStor = b.getStor ∧ d.getStor = raw.getStor ∧ cdw s 4 < 2^128 ∧ cdw s 36 < 2^128 ∧ cdw s 324 < 2^128 ∧
      (∀ n, 128+n < 2^256 → Room M 128 n) ∧ SFunc.Run prog s (St b' (Nat.toB256 (cdw s 324) ::
        sliceLen s 292 :: slicePtr s 292 :: sliceLen s 260 :: slicePtr s 260 :: Nat.toB256 68 ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: t :: rest) M g) t_0d96_c65 (.returned raw) := by
  obtain ⟨_,_,_,_,_,_,init,final,_,_,_,_,_,_,hs,ht,hsur,start,body⟩ := dispatchFull image fresh sel run
  exact ⟨_,_,_,_,_,_,init,final,hs,ht,hsur,start,body⟩

end Blanc.Lift.FlatSafeOwner.Edit
