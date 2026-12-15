import FlatV.SignProof
import FlatV.LiveMemory

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {S : List B256}

def voteMem (s : Sevm) (M : Mem) (f : Nat) :=
  ((((((M.write 64 (Nat.toB256 (f+192)).toBytes).write
    f (Nat.toB256 (Sign.row s)).toBytes).write (f+32) (Nat.toB256 (Sign.account s)).toBytes).write
    (f+64) (Nat.toB256 (Sign.asked s)).toBytes).write (f+96) (Sign.flag s).toBytes).write
    (f+128) (Sign.voteNonce s).toBytes).write (f+160)
      (Nat.toB256 (if Sign.kind s = 2 then 0 else Sign.kind s)).toBytes

private theorem readWord (wf : Mem.Wf M) (i : Nat) (x : B256) :
    mword (M.write i x.toBytes) i = x := by
  rw [← toB256_toNat x]
  unfold mword
  rw [read_write_word wf,toB256_toU8_be]

private theorem sizeField {j n : Nat} {x : B256}
    (eq : j+32+30=n) (al : (j+30)%32=0) (old : M.size = j+30) :
    (M.write j x.toBytes).size = n := by
  subst n
  rw [Mem.size_write_word_at,old,ite_eq_right (by omega)]
  unfold ceil32
  split <;> omega

private theorem sizeFirst {x : B256} {n : Nat} (eq : f+32+30=n) (al : (f+30)%32=0)
    (poss : M.size = f+30 ∨ M.size = f+62) :
    (M.write f x.toBytes).size = n := by
  subst n
  rcases poss with a|a
  · exact sizeField rfl al a
  rw [Mem.size_write_word_at,a,ite_eq_left (by omega)]

theorem voteMemFrame {k : Nat} (atFree : f = if Sign.kind s = 2 then 450 else 770)
    (room : Room M f (192+k)) (aligned : M.size%32=0) (lo : f ≤ M.size) (hi : M.size ≤ f+63) :
    let m := voteMem s M f
    Room m (f+192) k ∧ m.size = f+192+30 ∧
      Sign.VoteAt s m f (Sign.asked s) (Sign.voteNonce s) := by
  have wf := room.wf
  have low := room.low
  have high := room.high
  unfold voteMem
  refine ⟨⟨by mem_disch,?_,by omega,by omega⟩,?_,?_⟩
  · mem_simp
  · have poss : M.size = f+30 ∨ M.size = f+62 := by split at atFree <;> omega
    have al : (f+30)%32=0 := by split at atFree <;> omega
    refine sizeField (by omega) (by omega) ?_
    refine sizeField (by omega) (by omega) ?_
    refine sizeField (by omega) (by omega) ?_
    refine sizeField (by omega) (by omega) ?_
    refine sizeField (by omega) (by omega) ?_
    refine sizeFirst (by omega) al ?_
    rw [Mem.size_write_word_at,ite_eq_left (by omega)]
    exact poss
  constructor
  · exact low
  all_goals
    unfold mword
    try simp (disch := mem_disch) only [read_write_disj]
    exact readWord (by mem_disch) _ _

def Allocated (S : List B256) (o : Outcome) : Prop :=
  ∃ (u : Devm) (N : Mem) (g j : Nat), Room N j 32 ∧ j ≤ N.size ∧
    N.size ≤ 50000 ∧ N.size%32=0 ∧ 1000 ≤ g ∧ o = .returned (St u S N g)

def CheckVote (s : Sevm) (b : Devm) (f G : Nat) : Prop :=
  ∀ (m : Mem) (g : Nat) (t : B256) (S' : List B256), G ≤ g+5000 →
    Room m (f+192) (100000-192) → m.size = f+192+30 →
    Sign.VoteAt s m f (Sign.asked s) (Sign.voteNonce s) → S'.length ≤ 17 →
    ∃ (u : Devm) (N : Mem) (h j : Nat) (x y : B256), Room N j 32 ∧ j ≤ N.size ∧
      N.size ≤ 50000 ∧ N.size%32=0 ∧ 1100 ≤ h ∧
      SFunc.RunExact prog s (St b (Nat.toB256 (Sign.proofLen s) ::
        Nat.toB256 (Sign.proofPtr s) :: Nat.toB256 f :: t :: S') m g) t_26cb_c105
        (.returned (St u (x :: y :: S') N h))

end Blanc.Lift.FlatSafeOwner.Live.Vote
