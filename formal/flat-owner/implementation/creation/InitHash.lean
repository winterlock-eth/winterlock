import FlatV.InitCalls
import FlatV.Registration

/-! The constructor's hashing helpers: an ABI encoding at the free pointer
hashed with KECCAK256, with or without the registration library's
rejection of a zero result. Each lemma is stated at any free pointer. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm
open _root_.Blanc.Lift.FlatSafeOwner (Room mword Keeps read128 read160)
open _root_.Blanc.Lift.FlatSafeOwner.Edit (factHash bindHash)
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f n : Nat} {tag : B256} {S : List B256}

/-- `abi.encode` ends at `32+k+f`: store the length, move the free
pointer, hash the `k` bytes after the length word and reject zero. -/
theorem nonzero {x y zero : B256} {k : Nat} (room : Room M f ((32+k)+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (32+k+f) :: zero :: x :: y :: tag :: S) M G)
      t_0768_c31 (.done (.returned d))) :
    let hash := kec (M.read (f+32) k).1
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+(32+k)) n ∧ Keeps M m f := by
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
  mem_simp

theorem tail16 : t_0768_c16 = t_0768_c31 := rfl

/-- The same encoding tail without the zero check (`keccak256(abi.encode(..))`). -/
theorem plain {x y : B256} {k : Nat} (room : Room M f ((32+k)+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (32+k+f) :: x :: y :: tag :: S) M G)
      t_0476_c4 (.done (.returned d))) :
    ∃ m gas, d = St b (Nat.toB256 (kec (M.read (f+32) k).1) :: S) m gas ∧
      Room m (f+(32+k)) n ∧ Keeps M m f := by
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
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,_,rfl,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
    rw [Nat.add_comm (32+k)]
  intro i l u
  unfold mword
  mem_simp

def domainWord (s : Sevm) (plan : Nat) :=
  Hk (be 32 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac ++
    be 32 (chainOf s) ++ be 32 (ownerOf s) ++ be 32 plan)

/-- `_domainOf(hash)`: the signing domain of a plan hash. -/
theorem domain {plan : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 plan :: tag :: S) M G) t_0903_c28 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (domainWord s plan) :: S) m gas ∧ Room m (f+160) n ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  rw [fp] at p
  onorm at p
  simp only [List.set] at p
  rw [show 160+f = 32+128+f by omega] at p
  have q := plain (k := 128) (n := n) (f := f) (p := p)
  obtain ⟨m,gas,eq,r,keep⟩ := q ⟨by mem_disch,by mem_simp; exact fp,lo,by omega⟩
  refine ⟨m,gas,?_,r,Keeps.thenKeep ?_ keep le_rfl⟩
  · rw [eq]
    simp (disch := mem_disch) only [read128,read_write_word,read_write_disj,Nat.add_assoc,
      Nat.reduceAdd,← toU8_append, kec_toU8, ← List.append_assoc,domainWord]
  intro i l u
  unfold mword
  mem_simp

private theorem factBody {r id : Nat} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 id :: Nat.toB256 r ::
      Nat.toB256 0x070115ea28abce3295eac257ee9490281ece0325f7a6a2961bd190a56573763e :: tag :: S) M G)
      t_0aec_c23 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (128+f) :: S) m gas ∧
      Room m f (128+n) ∧ Keeps M m f ∧ kec (m.read (f+32) 96).1 = factHash r id := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obr p with h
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

/-- `Registration.fact(role, id)` returns the nonzero registration fact. -/
theorem fact {r id : Nat} (room : Room M f (128+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: Nat.toB256 r :: tag :: S) M G)
      t_0732_c16 (.returned d)) :
    factHash r id ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 (factHash r id) :: S) m gas ∧
      Room m (f+128) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  simp only [List.set] at p
  obtain ⟨_,_,a,p⟩ := Member.call (k := 23) (by decide) rfl p
  obtain ⟨m,_,rfl,r',keep,word⟩ := factBody (M := (M.read 64 32).2) (n := n) (f := f) (id := id) (r := r)
    ⟨by mem_disch,fp,lo,hi⟩ a
  rw [tail16] at p
  obtain ⟨nz,_,_,rfl,left,last⟩ := nonzero (k := 96) (n := n) r' p
  rw [word] at nz
  rw [word]
  exact ⟨nz,_,_,rfl,left,Keeps.thenKeep (a := M) (b := (M.read 64 32).2) (by intro i l u; rfl)
    (keep.thenKeep last le_rfl) le_rfl⟩

/-- `Registration.bind(prior, link)` with the link's three words at `j`. -/
theorem bind {j prior context authority extra : Nat}
    (room : Room M f (192+n)) (hi : j+96 ≤ f)
    (ctx : mword M j = Nat.toB256 context) (auth : mword M (j+32) = Nat.toB256 authority)
    (acc : mword M (j+64) = Nat.toB256 extra)
    (run : SFunc.Run prog s (St b (Nat.toB256 j :: Nat.toB256 prior :: tag :: S) M G)
      t_094c_c29 (.returned d)) :
    let hash := bindHash prior context authority extra
    hash ≠ 0 ∧ ∃ m gas, d = St b (Nat.toB256 hash :: S) m gas ∧ Room m (f+192) n ∧ Keeps M m f := by
  obtain ⟨wf,fp,low,high⟩ := room
  unfold mword at ctx auth acc
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  rw [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,ctx,auth,acc,
    Nat.add_comm 64 f,List.set] at p
  have result := nonzero (k := 160) (n := n) (f := f) (p := p)
  obtain ⟨nz,_,_,eq,left,last⟩ := result ⟨by mem_disch,by mem_simp; exact fp,low,high⟩
  simp (disch := mem_disch) only [read160,read_extend,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at nz eq
  refine ⟨nz,_,_,eq,left,Keeps.thenKeep ?_ last le_rfl⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
