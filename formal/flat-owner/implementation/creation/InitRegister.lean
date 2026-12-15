import FlatV.InitFact

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatSafeOwner FlatSafeOwner.Edit
set_option autoImplicit false
set_option maxHeartbeats 3500000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f : Nat} {tag : B256} {S : List B256}

/-- The field writer receives the exact nonzero registration stamp. -/
theorem register {domain hp extra authority prior ptr target digest epoch count : Nat} {zero : B256}
    (room : Room M f (608+15160))
    (size : target < 2^128) (outside : hp+96 ≤ f)
    (head : HeadAt M hp digest epoch count) (he : epoch < 2^64) (hc : count < 2^64)
    (p : SFunc.RunCut cert.prog s [] (St b (Nat.toB256 domain :: zero :: Nat.toB256 hp :: Nat.toB256 extra ::
      Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 0 :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G)
      t_0554_c19 (.done (.returned d))) :
    let ctx := contextHash domain target digest epoch count
    let hash := bindHash prior ctx authority extra
    hash ≠ 0 ∧ ∃ c m g y, c.getStor = b.getStor ∧ c.logs = b.logs ∧ Room m (f+480) (128+15160) ∧ Keeps M m f ∧
      SFunc.RunCut cert.prog s [] (St c (Nat.toB256 hash :: y :: Nat.toB256 ctx :: Nat.toB256 hp :: Nat.toB256 extra ::
        Nat.toB256 authority :: Nat.toB256 prior :: Nat.toB256 0 :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) m g)
        t_05da_c19 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  obtain ⟨h,e,c⟩ := head
  unfold mword at h e c
  ow at p
  okec at p
  ow at p
  onorm at p
  rw [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,
    and128,Nat.mod_eq_of_lt size,h,e,c,fp] at p
  onorm at p
  obtain ⟨_,_,reg,p⟩ := Member.call (k := 22) (by decide) rfl p
  simp only [Nat.reducePow] at he
  simp only [mask64,Nat.mod_eq_of_lt he,Nat.reducePow,Nat.add_comm 64 f,List.set] at reg
  mem_simp at reg
  onorm at reg
  have len : (2^256+(2^256+(192+f)-f)%2^256-32)%2^256 = 160 := by omega
  simp only [Nat.reducePow] at len
  simp only [len,Nat.add_comm 32 f] at reg
  simp (disch := mem_disch) only [read160,read_extend,read_write_disj,read_write_word,
    Nat.add_assoc,Nat.reduceAdd,← toU8_append,kec_toU8,← List.append_assoc] at reg
  have result := stampWord (n := 128+15160) (f := f+288)
    (context := contextHash domain target digest epoch count)
    (authority := authority) (extra := extra) (run := reg)
  obtain ⟨nz,_,_,rfl,r,k⟩ := result
    ⟨by mem_disch,by mem_simp; congr 1; omega,by omega,by omega⟩
    (by omega)
    (by unfold mword; mem_simp; rfl)
    (by unfold mword; rw [Nat.add_comm (192+f) 32]; mem_simp)
    (by unfold mword; rw [show 192+f+64 = 32+(32+(192+f)) by omega]; mem_simp)
  rw [show f+288+192 = f+480 by omega] at r
  refine ⟨nz,_,_,_,_,rfl,rfl,r,Keeps.thenKeep ?_ k (by omega),p⟩
  intro i l u
  unfold mword
  mem_simp

end Blanc.Lift.Init.Member
