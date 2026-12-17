import FlatV.ConfigHash

/-! `configureDigest(signer, id, enable, deadline)` (entry 85):
`_statement(Op.Configure, signer, keccak256(abi.encode(id, enable, deadline)))`. -/
namespace Blanc.Lift.FlatSafeOwner.Config
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The signed body: the profile ID, the flag and the deadline. -/
def configBody (id enable deadline : Nat) : Nat :=
  Hk (be 32 id ++ be 32 enable ++ be 32 (deadline % 2^64))

/-- The configure digest with operation code 0 for `signer` in state `b`. -/
def configDigestWord (s : Sevm) (b : Devm) (signer id enable deadline : Nat) : Nat :=
  statementWord s (planWord s b % 2^256) 0 signer ((rowView s b signer).stamp % 2^256)
    (configBody id enable deadline)

theorem configDigestWord_state {a : Devm} {signer id enable deadline : Nat} (h : a.state = b.state) :
    configDigestWord s a signer id enable deadline = configDigestWord s b signer id enable deadline := by
  unfold configDigestWord
  rw [planWord_state h, rowView_state h]

theorem digest {signer id enable deadline f n : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (16384+n)) (hs : signer < 2^128) (he : enable < 2)
    (run : SFunc.Run prog s (St b (Nat.toB256 deadline :: Nat.toB256 enable :: Nat.toB256 id ::
      Nat.toB256 signer :: tag :: S) M G) t_1054_c85 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧
      d = St a (Nat.toB256 (configDigestWord s b signer id enable deadline) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 16384 ∧ Keeps M m f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  mnorm [fp] at p
  obtain ⟨_,_,e,p⟩ := cfgEnter (k := 165) (by decide) rfl p
  have q := e.cut
  clear e
  ow at q
  mnorm [fp, mask64, List.set] at q
  simp only [show 96 + (32 + f) = f + 128 by omega,
    show ∀ k, 32 + (f + k) = f + (32 + k) from fun k => by omega, Nat.reduceAdd] at q
  simp only [Nat.add_comm 32 f] at q
  enclen f 128 at q
  okec at q
  onorm at q
  simp (disch := mem_disch) only [read_96, read_write_word, read_write_disj, read_extend,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at q
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  obtain ⟨a3,m3,_,f3,sa3,rfl,r3,l3,u3,k3⟩ :=
    statementCut (f := f+128) (n := 7424+n) fork ⟨by mem_disch, by mem_simp, by omega, by omega⟩ (by decide) hs q
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  refine ⟨a3,m3,gas,f3,sa3,St.congrStack ?_,⟨r3.wf,r3.free,r3.low,by have := r3.high; omega⟩,
    by omega,by omega,?_⟩
  · have e1 := Nat.mod_mod_of_dvd deadline (show 2^64 ∣ 2^256 by decide)
    have e2 : (if ¬enable = 0 then 1 else 0) = enable := by split <;> omega
    simp only [Nat.reducePow] at e1
    simp only [List.set, e1, e2, Hk_mod, configDigestWord, configBody, Nat.reducePow]
  · refine Keeps.thenKeep ?_ k3 (by omega)
    intro i a h
    unfold mword
    mem_simp

end Blanc.Lift.FlatSafeOwner.Config
