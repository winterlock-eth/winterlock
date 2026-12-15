import FlatV.SignVoteMemory
import FlatV.SignStatement

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f free G u asked : Nat} {tag n : B256} {S : List B256}

/-- The vote encoder accepts all canonical fields. Neither the message flag
nor the kind has to be derived from a Safe signature envelope here. -/
theorem encodeWords {z acct bit which : Nat}
    (fork : CoveredFork s.benvStat.fork) (room : Room M free (1536+u)) (outside : f+192 ≤ free)
    (_lower : 128 ≤ f) (r : mword M f = Nat.toB256 z)
    (a : mword M (f+32) = Nat.toB256 acct) (dig : mword M (f+64) = Nat.toB256 asked)
    (msg : mword M (f+96) = Nat.toB256 bit) (num : mword M (f+128) = n)
    (choice : mword M (f+160) = Nat.toB256 which)
    (hr : z < 2^128) (ha : acct < 2^160) (flag : bit ≤ 1) (choiceSmall : which < 256)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: tag :: S) M G) t_078a_c82 (.returned d)) :
    ∃ m gas child, Room m free (1536+u) ∧ Keeps M m free ∧
      kec (m.read (free+32) 192).1 = Hk (be 32 z ++ be 32 acct ++ be 32 asked ++
        be 32 bit ++ be 32 n.toNat ++ be 32 which) ∧
      SFunc.Run prog s (St b (Nat.toB256 (free+224) :: Nat.toB256 z :: Nat.toB256 6 ::
        Nat.toB256 2091 :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S) m gas) t_0810_c123 (.returned child) ∧
      d.memory = child.memory ∧
      (∀ a, child.stack = a :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S → d.stack = a :: S) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold mword at r a dig msg num choice
  have p := run.cut
  ow at p
  onorm at p
  simp only [read_snd,read_extend,fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_extend,read_write_disj,r,a,dig,msg,num,choice,
    Nat.add_comm 32 free,Nat.add_assoc,Nat.reduceAdd] at p
  onorm at p
  obtain ⟨child,Y,_,same,len,⟨gas,guard⟩,stack,p⟩ := capture (k := 123) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 1 at len
  obtain ⟨ans,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  refine ⟨_,gas,child,⟨by mem_disch,?_,lo,hi⟩,?_,?_,guard,rfl,?_⟩
  · mem_simp
    exact fp
  · intro i l h
    unfold mword
    mem_simp
  · have boolean : (if ¬bit = 0 then 1 else 0) = bit := by split <;> omega
    rw [boolean,← toB256_toNat n,and128,Nat.mod_eq_of_lt hr]
    rw [show (192:Nat) = 32 + 160 from rfl, read_split, read160]
    simp (disch := mem_disch) only [read_extend,read_write_word,read_write_disj,Nat.add_assoc,
      Nat.reduceAdd,← toU8_append,← List.append_assoc,kec_toU8]
    rw [toB256_toNat]
  intro x hx
  rw [stack] at hx
  rw [← (List.cons.inj hx).1]
  rfl

theorem encode (fork : CoveredFork s.benvStat.fork) (room : Room M free (1536+u)) (outside : f+192 ≤ free)
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: tag :: S) M G) t_078a_c82 (.returned d)) :
    ∃ m gas child, Room m free (1536+u) ∧ Keeps M m free ∧
      kec (m.read (free+32) 192).1 = Hk (voteBytes s asked n) ∧
      SFunc.Run prog s (St b (Nat.toB256 (free+224) :: Nat.toB256 (row s) :: Nat.toB256 6 ::
        Nat.toB256 2091 :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S) m gas) t_0810_c123 (.returned child) ∧
      d.memory = child.memory ∧
      (∀ a, child.stack = a :: Nat.toB256 0 :: Nat.toB256 f :: tag :: S → d.stack = a :: S) := by
  exact encodeWords (bit:=if kind s = 2 then 1 else 0) fork room outside vote.lo vote.row
    vote.account vote.digest vote.message vote.nonce vote.which hr (account_lt s)
    (by split <;> decide) (by split <;> omega) run

end Blanc.Lift.FlatSafeOwner.Sign
