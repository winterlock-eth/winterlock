import FlatV.EditDigestEncoding

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

private theorem passed {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_0e7a_c15 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_0eb1_c15 (.done (.returned d)) := by
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  exact ⟨eqCheck_ne_zero h,_,p⟩

private theorem checked {flag blank empty issuer survivor len : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: blank :: empty :: issuer :: survivor :: len :: S) M G)
      t_0e70_c14 (.done (.returned d))) :
    flag = 0 ∧ len = 0 ∧ ∃ g, SFunc.RunCut prog s []
      (St b (blank :: empty :: issuer :: survivor :: len :: S) M g) t_0eb1_c15 (.done (.returned d)) := by
  ow at p
  obrto p with h
  swap
  · exact (h (passed p).1).elim
  walk 4 at p
  obtain ⟨ok,rest⟩ := passed p
  exact ⟨h,eqCheck_ne_zero (eqCheck_eq_zero ok),rest⟩

private theorem calldataEncoding (room : Room M f (224+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 68 :: tag :: S) M G)
      t_3489_c99 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (224+f) :: S) m gas ∧
      Room m f (224+n) ∧ kec (m.read (f+32) 192).1 = Hk (editKeyBytes s) := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 141) (by decide) rfl p
  rw [Nat.add_comm 32 f] at a
  obtain ⟨_,_,rfl,r,_,_,last⟩ := encode_key (lenWord := 32) (pad := 0) (n := n) room a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show f+32+192 = 224+f by omega]
  exact ⟨_,_,rfl,r,by rw [last,kec_toU8]⟩

def Blank (m : Mem) (i : Nat) :=
  mword m i = Nat.toB256 0 ∧ mword m (i+32) = Nat.toB256 0 ∧
  mword m (i+64) = Nat.toB256 0 ∧ mword m (i+96) = Nat.toB256 0 ∧
  mword m (i+128) = Nat.toB256 0 ∧ mword m (i+160) = Nat.toB256 0

theorem blankEncoding {j : Nat} (room : Room M f (224+n))
    (outside : j+192 ≤ f) (zero : Blank M j)
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 j :: tag :: S) M G)
      t_33a2_c124 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (224+f) :: S) m gas ∧
      Room m f (224+n) ∧ kec (m.read (f+32) 192).1 = Hk (List.replicate 192 0) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨a,b,c,u,v,w⟩ := zero
  unfold mword at a b c u v w
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,a,b,c,u,v,w] at eq
  onorm at eq
  cases eq
  rw [show 32+f+192 = 224+f by omega]
  refine ⟨_,_,rfl,⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  rw [show (192:Nat) = 32 + 160 from rfl, read_split, read160]
  simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,Nat.add_comm 32 f,Nat.add_assoc,
    Nat.reduceAdd,← toU8_append,kec_toU8]
  apply congrArg Hk
  decide

private theorem keyLength (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (224+f) - f) % 2^256 - 32) = Nat.toB256 192 := by
  rw [show 2^256 + (2^256 + (224+f) - f) % 2^256 - 32 = 2^256 + 192 by omega, ← toB256_mod]
  rfl

private theorem lastHash {xs ys : List Nat} {blank empty issuer survivor len : B256}
    (room : Room M f (224+n)) (word : kec (M.read (f+32) 192).1 = Hk xs)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (224+f) :: Nat.toB256 (Hk ys) :: blank ::
        empty :: issuer :: survivor :: len :: S) M G) t_0e57_c65 (.done (.returned d))) :
    len = 0 ∧ Hk xs = Hk ys ∧ ∃ m g, Space m n ∧ SFunc.RunCut prog s []
      (St b (blank :: empty :: issuer :: survivor :: len :: S) m g) t_0eb1_c15 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  walk 2 at p
  onorm at p
  rw [fp] at p
  onorm at p
  have size := keyLength f
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 f] at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,word] at p
  obtain ⟨flag,zero,_,q⟩ := checked p
  refine ⟨zero,?_,_,_,⟨f+224,by mem_disch,?_,by omega,by omega⟩,q⟩
  · by_contra h
    rw [ite_eq_left h] at flag
    contradiction
  mem_simp
  rw [Nat.add_comm 224]

private theorem compareBlank {blank empty issuer survivor len a b1 c : B256}
    (room : Room M f (224+(224+n))) (word : kec (M.read (f+32) 192).1 = Hk (List.replicate 192 0))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (224+f) :: blank :: empty :: issuer ::
        survivor :: len :: a :: b1 :: c :: Nat.toB256 68 :: S) M G) t_0e30_c65 (.done (.returned d))) :
    len = 0 ∧ Hk (editKeyBytes s) = Hk (List.replicate 192 0) ∧ ∃ m g, Space m n ∧ SFunc.RunCut prog s []
      (St b (blank :: empty :: issuer :: survivor :: len :: a :: b1 :: c :: Nat.toB256 68 :: S) m g)
      t_0eb1_c15 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 99) (by decide) rfl p
  onorm at a
  rw [fp] at a
  onorm at a
  have size := keyLength f
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 f] at a
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow,word] at a
  onorm at a
  obtain ⟨_,_,rfl,r,w⟩ := calldataEncoding (f := 224+f) (n := n) (run := a)
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  exact lastHash r w p

/-- Deletion requires an occupied row, a zero-length proof and the blank key's hash. -/
theorem delete_guard {empty issuer survivor possessionLen a b1 c t signer : B256}
    (_fork : CoveredFork s.benvStat.fork) (space : Room M f (640+n))
    (p : SFunc.RunCut prog s [] (St b (empty :: issuer :: survivor :: possessionLen ::
        a :: b1 :: c :: Nat.toB256 68 :: t :: signer :: tag :: S) M G) t_0de8_c65 (.done (.returned d))) :
    empty = 0 ∧ possessionLen = 0 ∧ Hk (editKeyBytes s) = Hk (List.replicate 192 0) ∧
      ∃ u gas blankPtr, u.getStor = b.getStor ∧ u.logs = b.logs ∧ Space u.memory n ∧
        SFunc.RunCut prog s [] (St u (blankPtr :: empty :: issuer :: survivor :: possessionLen ::
          a :: b1 :: c :: Nat.toB256 68 :: t :: signer :: tag :: S) u.memory gas)
          t_0eb1_c15 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := space
  ow at p
  obrto p with h
  swap
  · exact (h (checked p).1).elim
  ow at p
  obtain ⟨_,_,run,p⟩ := call (k := 124) (by decide) rfl p
  onorm at run
  rw [fp] at run
  onorm at run
  mem_simp at run
  onorm at run
  obtain ⟨_,_,rfl,r,w⟩ := blankEncoding (j := f) (f := f+192) (n := 224+n) (run := run)
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ le_rfl
    (by unfold Blank mword; mem_simp; simp)
  obtain ⟨zero,eq,m,gas,left,p⟩ := compareBlank r w p
  exact ⟨h,zero,eq,St b [] m gas,gas,_,rfl,rfl,left,p⟩

/-- The mask fits in the final byte of a canonical edit key. -/
theorem blank_rights (size : Fits s 68) (eq : editKeyBytes s = List.replicate 192 0) :
    keyWord s 68 160 = 0 := by
  have last : (editKeyBytes s).getD 191 0 = 0 := by
    rw [eq, List.getD_replicate _ (by decide)]
  unfold editKeyBytes at last
  rw [List.getD_append_right _ (by simp only [List.length_append,be_length]; decide)] at last
  simp only [List.length_append,be_length,Nat.reduceAdd,Nat.reduceSub] at last
  rw [be_getD _ _ _ (by decide)] at last
  have small : keyWord s 68 160 < 256 := size.mask
  simpa only [Nat.reduceSub,pow_zero,Nat.div_one,Nat.mod_eq_of_lt small] using last

end Blanc.Lift.FlatSafeOwner.Edit
