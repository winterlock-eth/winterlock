import FlatV.SignStatement

/-! The vote's statement in `_vote` (join 60 from t_2e20): `abi.encode(v)` written inline at the free
pointer, then entry 152 stores its length, moves the free pointer, hashes it and jumps to
`_statementOf` (192) with the row's stamp read from the header. -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f x y fe G asked idx : Nat} {tag n : B256} {S : List B256}
  {r : RowData}

theorem encode (fork : CoveredFork s.benvStat.fork) (frame : Held M f x y fe r)
    (vote : VoteAt s M f asked n) (hr : row s < 2^128) (hk : kind s ≤ 2)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_2e20_c60 (.done (.returned d))) :
    ∃ a m g fe', a.state = b.state ∧ Room m fe' 90752 ∧ fe ≤ fe' ∧ Keeps M m fe ∧
      SFunc.RunCut prog s [] (St a (Nat.toB256 (approvalWord s b r.stamp asked n) :: Nat.toB256 y ::
        Nat.toB256 11985 :: Nat.toB256 idx :: Nat.toB256 y :: Nat.toB256 x ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 f :: tag :: S) m g) t_2ec9_c60 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := frame.room
  have st := frame.key.stamp
  have plo := frame.key.lo
  have phi := frame.key.hi
  have rw0 := vote.row
  have ac := vote.account
  have dg := vote.digest
  have ms := vote.message
  have nn := vote.nonce
  have wh := vote.which
  unfold mword at st rw0 ac dg ms nn wh
  have msg : ((flag s =? Nat.toB256 0) =? Nat.toB256 0) = flag s := by
    unfold flag
    split <;> rfl
  have acct : Nat.toB256 (account s) &&& Nat.toB256 1461501637330902918203684832716283019655932542975 =
      Nat.toB256 (account s) := by
    have low := account_lt s
    have m : account s % 2^256 &&& 1461501637330902918203684832716283019655932542975 % 2^256 = account s := by
      rw [Nat.mod_eq_of_lt (by omega : account s < 2^256),
        show (1461501637330902918203684832716283019655932542975 : Nat) % 2^256 =
          1461501637330902918203684832716283019655932542975 by decide, and_160, Nat.mod_eq_of_lt low]
    rw [and_eq, m]
  have lane : (if kind s = 2 then 0 else kind s) < 256 := by split <;> omega
  have r128 : row s &&& 340282366920938463463374607431768211455 = row s := by
    rw [and128]; exact Nat.mod_eq_of_lt hr
  ow at p
  mnorm [st, rw0, ac, dg, ms, nn, wh, fp, Nat.add_comm 32 x, List.set, msg, acct, r128] at p
  obtain ⟨_,_,e,p⟩ := call (k := 152) (by decide) rfl p
  have q := e.cut
  clear e
  ow at q
  mnorm [fp, List.set] at q
  have len : Nat.toB256 (2^256 + (2^256 + (32 + (fe + 192)) - fe) % 2^256 - 32) = Nat.toB256 192 := by
    rw [← toB256_mod]
    congr 1
    omega
  simp only [Nat.reducePow] at len
  simp only [len] at q
  okec at q
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  have e1 : (Nat.toB256 (32 + fe)).toNat = 32 + fe := by rw [toNat_toB256']; omega
  have e2 : (Nat.toB256 192).toNat = 192 := rfl
  simp only [keccak_eq, e1, e2] at q
  rw [← toB256_toNat n] at q
  unfold flag at q
  simp (disch := mem_disch) only [read_192, read_extend, read_write_word, read_write_disj, Nat.add_assoc,
    ← toU8_append, kec_toU8, ← List.append_assoc] at q
  obtain ⟨a,m,g,fe',same,rfl,room',lo',up',keep'⟩ := statementOfRun (n := 90752) (f := 32 + (fe + 192))
    (body := Hk (voteBytes s asked n)) (stamp := r.stamp) (signer := row s) fork
    ⟨by mem_disch,by mem_simp,by omega,by omega⟩ (by decide) q.uncut
  have e3 : row s % 2^256 = row s := Nat.mod_eq_of_lt (cdw_lt ..)
  have e4 : Hk (voteBytes s asked n) % 2^256 = Hk (voteBytes s asked n) := Nat.mod_eq_of_lt (Hk_lt _)
  rw [e3, e4] at p
  refine ⟨a,m,g,fe',same,room',by omega,?_,p⟩
  refine Keeps.thenKeep ?_ keep' (by omega)
  intro i l h
  unfold mword
  mem_simp

end Blanc.Lift.FlatSafeOwner.Sign
