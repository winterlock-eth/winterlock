import FlatV.RowMemory

/-! Compute the three hashes over the exact memory windows used by the compiled method. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem lengthWord (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (96 + f) - f) % 2^256 - 32) = Nat.toB256 64 := by
  rw [show 2^256 + (2^256 + (96 + f) - f) % 2^256 - 32 = 2^256 + 64 by omega, ← toB256_mod]
  rfl

theorem hashBody {f z n : Nat} (room : Room M f (96+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (96+f) :: Nat.toB256 z :: Nat.toB256 3 :: tag :: S) M G)
      t_0810_c123 (.returned d)) :
    ∃ m gas, Room m (f+96) n ∧ Keeps M m f ∧ SFunc.RunCut prog s [] (St b
      (Nat.toB256 (kec (M.read (f+32) 64).1) :: Nat.toB256 z :: Nat.toB256 3 :: tag :: S) m gas)
      t_172f_c95 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp] at p
  onorm at p
  have size := lengthWord f
  simp only [Nat.reducePow] at size
  simp only [size] at p
  simp only [Nat.add_comm 32 f, Nat.add_comm 96 f] at p
  simp (disch := mem_disch) only [read_snd, read_extend, read_write_word, read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp

def domainWord (s : Sevm) (plan : Nat) :=
  Hk (be 32 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac ++
    be 32 (chainOf s) ++ be 32 (ownerOf s) ++ be 32 plan)

theorem read128 (m : Mem) (i : Nat) :
    (m.read i 128).1 = (m.read i 32).1 ++ ((m.read (i+32) 32).1 ++
      ((m.read (i+64) 32).1 ++ (m.read (i+96) 32).1)) := by
  rw [show (128:Nat) = 32 + 96 from rfl, read_split, read_96]

theorem domainLength (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (160 + f) - f) % 2^256 - 32) = Nat.toB256 128 := by
  rw [show 2^256 + (2^256 + (160 + f) - f) % 2^256 - 32 = 2^256 + 128 by omega, ← toB256_mod]
  rfl

theorem hashDomain {body z : B256} {role f n : Nat} (room : Room M f (160+n)) (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (body :: z :: Nat.toB256 role :: tag :: S) M G) t_172f_c95 (.done (.returned d))) :
    ∃ m gas, Room m (f+160) n ∧ Keeps M m f ∧ SFunc.RunCut prog s [] (St (afterSload s b (Nat.toB256 1))
      (Nat.toB256 (domainWord s (sto b s.currentTarget 1)) :: Nat.toB256 0 :: body :: z :: Nat.toB256 role :: tag :: S)
      m gas) t_1796_c139 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run
  ow at p
  okec at p
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  have sz := domainLength f
  simp only [Nat.reducePow] at sz
  simp only [sz,List.set] at p
  simp only [Nat.add_comm 32 f,Nat.add_comm 160 f] at p
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,read128,Nat.add_assoc,Nat.reduceAdd,
    ← toU8_append, kec_toU8, ← List.append_assoc] at p
  refine ⟨_,_,⟨by mem_disch,?_,by omega,by omega⟩,?_,p⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp

def statementWord (dom role z stamp body : Nat) :=
  Hk (be 32 dom ++ be 32 role ++ be 32 z ++ be 32 stamp ++ be 32 body)

theorem read160 (m : Mem) (i : Nat) :
    (m.read i 160).1 = (m.read i 32).1 ++ ((m.read (i+32) 32).1 ++
      ((m.read (i+64) 32).1 ++ ((m.read (i+96) 32).1 ++ (m.read (i+128) 32).1))) := by
  rw [show (160:Nat) = 32 + 128 from rfl, read_split, read128]

theorem packStatement {f role z body dom stamp n : Nat} (room : Room M f (192+n)) (hz : z < 2^128)
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 body :: Nat.toB256 stamp ::
      Nat.toB256 z :: Nat.toB256 role :: Nat.toB256 dom :: tag :: S) M G) t_359d_c150 (.returned d)) :
    ∃ m gas, Room m f (192+n) ∧ Keeps M m f ∧ kec (m.read (f+32) 160).1 = statementWord dom role z stamp body ∧
      d = St b (Nat.toB256 (f+192) :: S) m gas := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,u,f1,p⟩ := enter (k := 151) (by decide) rfl p
  have q := f1.cut
  ow at q
  obrto q with h
  · exact (SFunc.RunCutP.false_of_noOk q (by decide)).elim
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  cases eq
  ow at p
  obtain ⟨_,last⟩ := ric_ret p
  onorm at last
  simp only [List.set, and128, Nat.add_comm 32 f, Nat.add_assoc, Nat.reduceAdd] at last
  rw [Nat.mod_eq_of_lt hz] at last
  cases last
  refine ⟨_,_,⟨by mem_disch,?_,lo,hi⟩,?_,?_,rfl⟩
  · mem_simp
    exact fp
  · intro i a h
    unfold mword
    mem_simp
  simp (disch := mem_disch) only [read160,read_write_word,read_write_disj,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc,statementWord]

theorem hashStatement {f role z body n : Nat} (room : Room M f (192+n))
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 (f+192) :: Nat.toB256 0 :: Nat.toB256 body ::
      Nat.toB256 z :: Nat.toB256 role :: tag :: S) M G) t_17ba_c139 (.done (.returned d))) :
    d.stack = Nat.toB256 (kec (M.read (f+32) 160).1) :: S ∧ Room d.memory (f+192) n ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run
  ow at p
  okec at p
  ow at p
  obtain ⟨_,last⟩ := ric_ret p
  onorm at last
  simp only [List.set, fp] at last
  onorm at last
  have size : Nat.toB256 (2^256 + (2^256 + (f+192) - f) % 2^256 - 32) = Nat.toB256 160 := by
    rw [show 2^256 + (2^256 + (f+192) - f) % 2^256 - 32 = 2^256 + 160 by omega, ← toB256_mod]
    rfl
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 f] at last
  simp (disch := mem_disch) only [read_snd, read_extend, read_write_word, read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at last
  cases last
  simp only [St.memory,St.stack]
  refine ⟨trivial,⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
  intro i a h
  unfold mword
  mem_simp
end Blanc.Lift.FlatSafeOwner
