import FlatV.ResetDigestEncoding
import FlatV.DigestMemory

/-! `resetDigest(signer, next, accepting, deadline)` (entry 97, join 16):
`_statement(accepting ? Accept : Release, signer, keccak256(abi.encode(head(signer >> 64),
next, deadline)))`. -/
namespace Blanc.Lift.FlatSafeOwner.Reset
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- Role 0 is the release (op 4), role 1 the acceptance (op 5). The statement binds the
signer row's stamp and the plan through the domain, the signer group's head, the plan
and the deadline. -/
def resetHash (s : Sevm) (b : Devm) (role deadline : Nat) :=
  statementWord s (planWord s b % 2^256) (role+4) (cdw s 4) ((rowView s b (cdw s 4)).stamp % 2^256)
    (resetBody s (headOf s b (cdw s 4)) deadline)

theorem resetHash_state {a : Devm} {role deadline : Nat} (h : a.state = b.state) :
    resetHash s a role deadline = resetHash s b role deadline := by
  unfold resetHash
  rw [planWord_state h, rowView_state h, headOf_state h]

/-- The signer group's head, the ABI body and the signed statement. -/
def digestSpace := 4384 + 288 + 8832

private theorem digest_path {role op deadline : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (hd : deadline < 2^64)
    (hop : op = role + 4) (hrole : role ≤ 1) (room : Room M f (digestSpace+n))
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 op :: Nat.toB256 3390 :: Nat.toB256 0 ::
      Nat.toB256 deadline :: Nat.toB256 role :: Nat.toB256 36 :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0d0a_c16 (.done (.returned d))) :
    ∃ a m g fe, a.state = b.state ∧ d = St a (Nat.toB256 (resetHash s b role deadline) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + digestSpace ∧ Keeps M m f ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold digestSpace at hi
  ow at p
  onorm at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 89) (by decide) rfl p
  have m4 : (340282366920938463463374607431768211455 &&& cdw s 4) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 / 18446744073709551616 =
      cdw s 4 / 2^64 % 2^64 := by
    rw [mask128]
    omega
  rw [m4] at e
  have hg : cdw s 4 / 2^64 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  obtain ⟨a1,m1,_,hp,f1,sa1,rfl,hin,r1,l1,u1,k1⟩ :=
    headPubRun (n := 288+8832+n) fork ⟨wf,fp,lo,by omega⟩ hg e
  clear e
  have hd' := hin.digest
  have he := hin.epoch
  have hw := hin.writes
  have hh := hin.hi
  have hl := hin.lo
  have wf1 := r1.wf
  have fp1 := r1.free
  have lo1 := r1.low
  have hi1 := r1.high
  have hb := headOf_bounds s b (cdw s 4)
  unfold headOf at hb
  dsimp only at hb
  ow at p
  mnorm [fp1] at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 127) (by decide) rfl p
  simp only [List.set] at e
  unfold mword at hd' he hw
  obtain ⟨m2,_,rfl,r2,k2,body,era,who⟩ := digestEncoding (M := m1.extend 64 32) (f := f1) (n := 8832+n)
    (j := hp) (by unfold mword; rw [read_extend]; exact hd') (by unfold mword; rw [read_extend]; exact he)
    (by unfold mword; rw [read_extend]; exact hw) hb.2.1 hb.2.2 hd
    (by omega) ⟨by mem_disch,by rw [read_extend]; exact fp1,lo1,by omega⟩ e
  clear e
  have wf2 := r2.wf
  have fp2 := r2.free
  ow at p
  mnorm [fp2] at p
  enclen f1 288 at p
  okec at p
  onorm at p
  simp (disch := mem_disch) only [read_extend, read_write_disj, Nat.add_comm 32 f1, body] at p
  ow at p
  obtain ⟨_,_,e,p⟩ := Edit.call (k := 128) (by decide) rfl p
  obtain ⟨a3,m3,_,f3,sa3,rfl,r3,l3,u3,k3⟩ := statementCut (f := f1+288) (n := n) fork
    ⟨by mem_disch, by mem_simp, by omega, by omega⟩ (by omega) hs e.cut
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨a3,m3,gas,f3,sa3.trans sa1,St.congrStack ?_,r3,by omega,by unfold digestSpace; omega,?_,era,who⟩
  · subst hop
    simp only [List.set, resetHash, headOf, planWord_state sa1, rowView_state sa1, resetBody]
    rw [Nat.mod_eq_of_lt (Hk_lt _)]
  · refine k1.thenKeep (Keeps.thenKeep ?_ (k2.thenKeep (Keeps.thenKeep ?_ k3 (by omega)) le_rfl) l1) le_rfl
    · intro i a h
      unfold mword
      mem_simp
    · intro i a h
      unfold mword
      mem_simp

/-- Entry 97 computes the digest of a reset role and checks the plan's narrow fields. -/
theorem digest {role deadline : Nat}
    (fork : CoveredFork s.benvStat.fork) (hs : cdw s 4 < 2^128) (hd : deadline < 2^64)
    (hrole : role ≤ 1) (room : Room M f (digestSpace+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 deadline :: Nat.toB256 role :: Nat.toB256 36 ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0cf7_c97 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ d = St a (Nat.toB256 (resetHash s b role deadline) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + digestSpace ∧ Keeps M m f ∧ cdw s 36 < 2^64 ∧ cdw s 68 < 2^128 := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨nonzero,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at zero p
    have eq : role = 0 := by omega
    subst role
    exact digest_path fork hs hd rfl hrole room p
  walk 2 at p
  onorm at nonzero p
  have eq : role = 1 := by omega
  subst role
  exact digest_path fork hs hd rfl hrole room p

end Blanc.Lift.FlatSafeOwner.Reset
