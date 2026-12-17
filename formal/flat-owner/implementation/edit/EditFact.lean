import FlatV.EditUpdate

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/- The compiler's hash-and-reject-zero tail (`Registration.fact`, `bind` and `date`):
store the length, bump the free pointer, hash, revert on zero. -/
set_option hygiene false in
local macro "finish_tail" : tactic => `(tactic| (
    obtain ⟨wf,fp,lo,hi⟩ := room
    ow at p
    okec at p
    ow at p
    onorm at p
    rw [fp] at p
    onorm at p
    have length : Nat.toB256 (2^256 + (2^256 + (32+k+f) - f) % 2^256 - 32) = Nat.toB256 k := by
      rw [show 2^256 + (2^256 + (32+k+f) - f) % 2^256 - 32 = 2^256 + k by omega, ← toB256_mod]
      simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,toB256_mod]
    simp only [Nat.reducePow] at length
    simp only [length,Nat.add_comm 32 f] at p
    have kb : k < 2^256 := by omega
    simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
      toB256_toU8_be,toNat_toB256',Nat.mod_eq_of_lt kb] at p
    obrto p with h
    · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    ow at p
    obtain ⟨_,eq⟩ := ric_ret p
    cases eq
    refine ⟨?_,_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
    · onorm at h
      omega
    · mem_simp
      rw [Nat.add_comm (32+k)]
    intro i l u
    unfold mword
    mem_simp))

private theorem finish135 {x y zero : B256} {k : Nat} (room : Room M f ((32+k)+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (32+k+f) :: zero :: x :: y :: tag :: S) M G)
      t_1a98_c135 (.done (.returned d))) :
    let hash := kec (M.read (f+32) k).1
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+(32+k)) n ∧ Keeps M m f := by
  finish_tail

private theorem finish212 {x y zero : B256} {k : Nat} (room : Room M f ((32+k)+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (32+k+f) :: zero :: x :: y :: tag :: S) M G)
      t_1a98_c212 (.done (.returned d))) :
    let hash := kec (M.read (f+32) k).1
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+(32+k)) n ∧ Keeps M m f := by
  finish_tail

/-- The enum range check (entry 211) only reverts. -/
private theorem role {r : B256} (run : SFunc.Run prog s (St b (r :: tag :: S) M G) t_48ef_c211 (.returned d)) :
    ∃ gas, d = St b S M gas := by
  have p := run.cut
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨_,rfl⟩

private theorem fact {r id : Nat} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 id :: Nat.toB256 r ::
      Nat.toB256 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e :: tag :: S) M G)
      t_4924_c198 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (128+f) :: S) m gas ∧
      Room m f (128+n) ∧ Keeps M m f ∧ kec (m.read (f+32) 96).1 = factHash r id := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 211) (by decide) rfl p
  obtain ⟨_,rfl⟩ := role a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show 32+f+96 = 128+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_,?_⟩
  · mem_simp
    exact fp
  · intro i l u
    unfold mword
    mem_simp
  simp (disch := mem_disch) only [read_96,read_write_word,read_write_disj,Nat.add_comm 32 f,Nat.add_comm 64 (f+32),
    Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,factHash]

/-- `Registration.fact(role, profile)` (entry 135): a nonzero digest for this role and profile. -/
theorem grant {r id : Nat} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: Nat.toB256 r :: tag :: S) M G)
      t_1a62_c135 (.returned d)) :
    ∃ m g, d = St b (Nat.toB256 (factHash r id) :: S) m g ∧ Room m (f+128) n ∧ Keeps M m f ∧
      factHash r id ≠ 0 := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  obtain ⟨_,_,a,p⟩ := call (k := 198) (by decide) rfl p
  obtain ⟨m,_,rfl,r',keep,word⟩ := fact (M := (M.read 64 32).2) (n := n) (f := f) (id := id) (r := r)
    ⟨by mem_disch,fp,lo,hi⟩ a
  obtain ⟨nz,_,_,rfl,left,last⟩ := finish135 (k := 96) (n := n) r' p
  rw [word] at nz
  refine ⟨_,_,by rw [word],left,?_,nz⟩
  exact Keeps.thenKeep (a := M) (b := (M.read 64 32).2) (by intro i l u; rfl)
    (keep.thenKeep last le_rfl) le_rfl

/-- `Registration.bind(prior, Link(context, authority, extra))` (entry 201) on a link
struct at `j`: a nonzero stamp. -/
theorem stamp {j prior context authority extra : Nat}
    (room : Room M f (192+n)) (hi : j+96 ≤ f)
    (ctx : mword M j = Nat.toB256 context) (auth : mword M (j+32) = Nat.toB256 authority)
    (acc : mword M (j+64) = Nat.toB256 extra)
    (run : SFunc.Run prog s (St b (Nat.toB256 j :: Nat.toB256 prior :: tag :: S) M G)
      t_38c9_c201 (.returned d)) :
    let hash := bindHash prior context authority extra
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+192) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,low,high⟩ := room
  unfold mword at ctx auth acc
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,ctx,auth,acc,
    Nat.add_comm 64 f,List.set] at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  have result := finish212 (k := 160) (n := n) (f := f) (p := p)
  obtain ⟨nz,_,_,eq,left,last⟩ := result ⟨by mem_disch,by mem_simp; exact fp,low,high⟩
  simp (disch := mem_disch) only [read160,read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at nz eq
  refine ⟨nz,_,_,eq,left,Keeps.thenKeep ?_ last le_rfl⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
