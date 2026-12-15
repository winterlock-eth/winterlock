import FlatV.EditCalls

namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- Operation, current issuer stamp and exact body signed on this domain. -/
def signedHash (s : Sevm) (w : Nat → Nat) (op body : Nat) :=
  statementWord (domainWord s (w 1)) op (cdw s 4) (lookupData w (cdw s 4)).stamp body

theorem domain_bytes {body op : Nat}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (room : Room M f (160+(3*320+(192+n))))
    (run : SFunc.Run prog s (St b (Nat.toB256 body :: Nat.toB256 (cdw s 4) :: Nat.toB256 op :: tag :: S) M G)
      t_180c_c96 (.returned d)) :
    d.stack = Nat.toB256 (signedHash s (sto b s.currentTarget) op body) :: S ∧
      (∃ g, Room d.memory g n ∧ f ≤ g) ∧ Keeps M d.memory f := by
  obtain ⟨_,_,r,first,p⟩ := hashDomain room fork run.cut
  rw [show 3*320+(192+n) = 320+(320+(320+(192+n))) by omega] at r
  obtain ⟨st,⟨g,space,le⟩,last⟩ := digestFinish fork signer r p
  have eq : sto (afterSload s b (Nat.toB256 1)) s.currentTarget = sto b s.currentTarget :=
    funext (sto_afterSload s b _ s.currentTarget)
  rw [eq] at st
  exact ⟨st,⟨g,space,by omega⟩,first.thenKeep last (by omega)⟩

private theorem bodyLength (f : Nat) :
    Nat.toB256 (2^256 + (2^256 + (f+352) - f) % 2^256 - 32) = Nat.toB256 320 := by
  rw [show 2^256 + (2^256 + (f+352) - f) % 2^256 - 32 = 2^256 + 320 by omega, ← toB256_mod]
  rfl

theorem finish_body {x y z : B256} {op : Nat}
    (fork : CoveredFork s.benvStat.fork) (signer : cdw s 4 < 2^128)
    (room : Room M f (352+(160+(3*320+(192+n)))))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (f+352) :: Nat.toB256 (cdw s 4) :: Nat.toB256 op ::
      Nat.toB256 5018 :: Nat.toB256 0 :: x :: y :: z :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_083a_c103 (.done (.returned d))) :
    d.stack = Nat.toB256 (signedHash s (sto b s.currentTarget) op (kec (M.read (f+32) 320).1)) :: S ∧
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
  have result := domain_bytes (f := f+352) (n := n) fork signer (run := dom)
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

end Blanc.Lift.FlatSafeOwner.Edit
