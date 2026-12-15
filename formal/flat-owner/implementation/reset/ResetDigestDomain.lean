import FlatV.EditDomain

namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2240000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

private theorem bodyLength (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (f+256) - f) % 2^256 - 32) = Nat.toB256 224 := by
  rw [show 2^256 + (2^256 + (f+256) - f) % 2^256 - 32 = 2^256 + 224 by omega, ← toB256_mod]
  rfl

theorem finish_body {x y : B256} {op : Nat}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (room : Room M f (256+(160+(3*320+(192+n)))))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (f+256) :: Nat.toB256 (cdw s 4) :: Nat.toB256 op ::
      Nat.toB256 1964 :: Nat.toB256 0 :: x :: y :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_083a_c13 (.done (.returned d))) :
    d.stack = Nat.toB256 (signedHash s (sto b s.currentTarget) op (kec (M.read (f+32) 224).1)) :: S ∧
      (∃ g, Room d.memory g n ∧ f ≤ g) ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  okec at p
  ow at p
  obtain ⟨u,Y,_,_,len,⟨_,dom⟩,st,p⟩ := capture (k := 96) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨ans,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  onorm at dom
  rw [fp] at dom
  onorm at dom
  have size := bodyLength f
  simp only [Nat.reducePow] at size
  simp only [size, Nat.add_comm 32 f] at dom
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_word,read_write_disj,
    toB256_toU8_be,toNat_toB256',Nat.reduceMod,Nat.reducePow] at dom
  have result := domain_bytes (f := f+256) (n := n) fork signer (run := dom)
  obtain ⟨word,⟨g,space,le⟩,keep⟩ := result ⟨by mem_disch,by mem_simp,by omega,by omega⟩
  rw [st] at word
  rw [St.memory,St.stack]
  refine ⟨?_,⟨g,space,by omega⟩,?_⟩
  · rw [← (List.cons.inj word).1]
    rfl
  · intro i l h
    rw [keep i l (by omega)]
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Reset
