import FlatV.SignDomain

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

structure VoteAt (s : Sevm) (m : Mem) (f asked : Nat) (n : B256) : Prop where
  lo : 128 ≤ f
  row : mword m f = Nat.toB256 (Sign.row s)
  account : mword m (f+32) = Nat.toB256 (Sign.account s)
  digest : mword m (f+64) = Nat.toB256 asked
  message : mword m (f+96) = flag s
  nonce : mword m (f+128) = n
  which : mword m (f+160) = Nat.toB256 (if kind s = 2 then 0 else kind s)

private theorem choice {dst i j a u v w z : B256}
    (p : SFunc.RunCut prog s [] (St b (dst :: flag s :: i :: j :: a :: u :: v :: w :: z ::
      Nat.toB256 (kind s) :: S) M G) (t_170f_c24.branch t_1714_c24) (.done (.returned d))) :
    ∃ g, SFunc.RunCut prog s [] (St b (Nat.toB256 (if kind s = 2 then 0 else kind s) ::
      i :: j :: a :: u :: v :: w :: z :: Nat.toB256 (kind s) :: S) M g)
      t_1716_c25 (.done (.returned d)) := by
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨msg,_,p⟩
  · have ne : kind s ≠ 2 := by
      intro eq
      rw [flag,ite_eq_left eq] at zero
      contradiction
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    rw [ite_eq_right ne]
    exact ⟨_,p⟩
  have eq : kind s = 2 := by
    by_contra ne
    rw [flag,ite_eq_right ne] at msg
    exact msg rfl
  walk 2 at p
  rw [ite_eq_left eq]
  exact ⟨_,p⟩

private theorem voteCall {dd len ptr vote ret a b1 c d1 e f g h i : B256}
    (fork : CoveredFork s.benvStat.fork)
    (p : SFunc.RunCut prog s [] (St b (dd :: len :: ptr :: vote :: ret :: a :: b1 :: c :: d1 ::
      e :: f :: g :: h :: i :: tag :: S) M G) (.callNext 104 t_1722_c25) (.done (.returned d))) :
    ∃ after gas, SFunc.Run prog s (St b (len :: ptr :: vote :: ret :: a :: b1 :: c :: d1 ::
      e :: f :: g :: h :: i :: tag :: S) M gas) t_25c6_c104 (.returned after) ∧
      (Space after.memory 32 → Space d.memory 32) := by
  obtain ⟨after,Y,_,_,len,⟨_,a⟩,p⟩ := Edit.skip (k := 104) fork (by decide) (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))) p
  change Y.length = 2 at len
  obtain ⟨_,_,rfl⟩ := List.length_eq_two.mp len
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  exact ⟨after,_,a,id⟩

private theorem readWord (wf : Mem.Wf M) (i : Nat) (x : B256) :
    mword (M.write i x.toBytes) i = x := by
  rw [← toB256_toNat x]
  unfold mword
  rw [read_write_word wf,toB256_toU8_be]

private theorem voteFields {asked f k : Nat} {n : B256}
    (wf : Mem.Wf M) (lo : 128 ≤ f) (hi : f + (192+k) < 2^256) :
    let m := (((((((M.read 64 32).2.write 64 (Nat.toB256 (f+192)).toBytes).write
      f (Nat.toB256 (row s)).toBytes).write (f+32) (Nat.toB256 (account s)).toBytes).write
      (f+64) (Nat.toB256 asked).toBytes).write (f+96) (flag s).toBytes).write
      (f+128) n.toBytes).write (f+160) (Nat.toB256 (if kind s = 2 then 0 else kind s)).toBytes
    Room m (f+192) k ∧ VoteAt s m f asked n := by
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_⟩
  · mem_simp
  constructor
  · exact lo
  all_goals
    unfold mword
    try simp (disch := mem_disch) only [read_write_disj]
    exact readWord (by mem_disch) _ _

/-- At the vote call the six memory words match the decoded envelope, the
caller and the requested digest. A message always selects index zero. -/
theorem makeVote {asked : Nat} {n : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Space M 100000) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (p : SFunc.RunCut prog s [] (St b (n :: flag s :: Nat.toB256 (proofLen s) ::
      Nat.toB256 (proofPtr s) :: Nat.toB256 (kind s) :: Nat.toB256 (row s) ::
      Nat.toB256 (size s) :: Nat.toB256 (pos s) :: Nat.toB256 asked :: tag :: S) M G)
      t_16b3_c24 (.done (.returned d))) :
    ∃ f m gas t tail after, Room m (f+192) (100000-192) ∧ VoteAt s m f asked n ∧
      SFunc.Run prog s (St b (Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 f :: t :: tail) m gas) t_25c6_c104 (.returned after) ∧
      (Space after.memory 32 → Space d.memory 32) := by
  obtain ⟨f,wf,fp,lo,hi⟩ := room
  ow at p
  obtain ⟨_,p⟩ := choice (s := s) p
  ow at p
  obtain ⟨after,_,a,rest⟩ := voteCall fork p
  onorm at a
  rw [fp] at a
  onorm at a
  have caller : Nat.toB256 1461501637330902918203684832716283019655932542975 &&&
      s.caller.toB256 = Nat.toB256 (account s) := by
    have low := account_lt s
    have bound : account s < 2^256 := by omega
    rw [← toB256_toNat s.caller.toB256]
    unfold account at *
    onorm
    rw [Nat.and_comm,and_160,Nat.mod_eq_of_lt low]
  have msg : ((flag s =? Nat.toB256 0) =? Nat.toB256 0) = flag s := by
    unfold flag
    split <;> rfl
  have lane : (if kind s = 2 then 0 else kind s) < 256 := by split <;> omega
  have lane' : (if kind s = 2 then 0 else kind s) < 2^256 := by omega
  simp only [Nat.reducePow] at lane'
  rw [Nat.and_comm, and128, Nat.mod_eq_of_lt hr,caller,msg,Nat.mod_eq_of_lt lane',mask8,
    Nat.mod_eq_of_lt lane] at a
  simp only [Nat.add_comm 32, Nat.add_assoc, Nat.reduceAdd, Nat.add_comm 192 f] at a
  obtain ⟨room,vote⟩ := voteFields (k := 100000-192) (s := s) (asked := asked) (n := n) (M := M) (f := f) wf lo (by omega)
  exact ⟨f,_,_,_,_,after,room,vote,a,rest⟩

end Blanc.Lift.FlatSafeOwner.Sign
