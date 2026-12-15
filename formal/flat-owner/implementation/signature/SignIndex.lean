import FlatV.SignIndexArithmetic
import FlatV.SignNonce

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G f i asked : Nat} {tag : B256}
    {r : RowData} {S : List B256}

private theorem preserve {m : Mem} (frame : RowFrame M i 98000 r)
    (vote : VoteAt s M f asked (voteNonce s))
    (wf : Mem.Wf m) (same : ∀ j, mword m j = mword M j) :
    RowFrame m i 98000 r ∧ VoteAt s m f asked (voteNonce s) := by
  obtain ⟨lo,a,b,c,d,e,g⟩ := vote
  exact ⟨frame.scratch wf (fun i _ => same i),
    lo,(same _).trans a,(same _).trans b,(same _).trans c,(same _).trans d,
    (same _).trans e,(same _).trans g⟩

theorem index (outside : f+192 ≤ i) (frame : RowFrame M i 98000 r)
    (vote : VoteAt s M f asked (voteNonce s)) (hk : kind s ≤ 2)
    (height : r.height < 256) (startBound : r.start < 2^64)
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 (i+128) :: Nat.toB256 i ::
      Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
      Nat.toB256 f :: tag :: S) M G) t_26c8_c47 (.done (.returned d))) :
    ∃ idx gas m, RowFrame m i 98000 r ∧ VoteAt s m f asked (voteNonce s) ∧
      (r.height = 0 ∧ kind s ≠ 1 ∧ idx = 0 ∨
       r.height ≠ 0 ∧ kind s ≠ 2 ∧ r.start ≤ nonce s ∧ nonce s - r.start < 2^(r.height-1) ∧
       idx = 2*(nonce s - r.start) + kind s) ∧
      SFunc.RunCut prog s [] (St b (Nat.toB256 idx :: Nat.toB256 (i+128) :: Nat.toB256 i ::
        Nat.toB256 0 :: Nat.toB256 0 :: Nat.toB256 (proofLen s) :: Nat.toB256 (proofPtr s) ::
        Nat.toB256 f :: tag :: S) m gas) t_27ef_c50 (.done (.returned d)) := by
  have high := frame.room.high
  have wf := frame.room.wf
  have dep := frame.height
  have first := frame.start
  have msg := vote.message
  have lane := vote.which
  have n := vote.nonce
  unfold mword at dep first msg lane n
  ow at p
  rcases ric_branch p with ⟨tree,_,p⟩ | ⟨ordinary,_,p⟩
  swap
  · ow at p
    obrto p with kindOk
    · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
    onorm at ordinary kindOk p
    mem_simp at kindOk p
    rw [show i+128+128=i+256 by omega,dep] at ordinary
    rw [lane] at kindOk
    onorm at ordinary kindOk
    rw [mask8,Nat.mod_eq_of_lt height] at ordinary
    rw [mask8] at kindOk
    have ne : kind s ≠ 1 := by split at kindOk <;> omega
    refine ⟨0,_,_,?_,?_,Or.inl ⟨by omega,ne,rfl⟩,p⟩
    · exact frame.scratch (by mem_disch) (by intro j lo; unfold mword; mem_simp)
    · exact (preserve frame vote (by mem_disch) (by intro j; unfold mword; mem_simp)).2
  ow at p
  obrto p with tx
  swap
  · exact (tx (short48 p).1).elim
  ow at p
  obrto p with enough
  swap
  · exact (enough (short49 p).1).elim
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 112) (by decide) rfl p
  onorm at tree tx a
  mem_simp at tx a
  rw [show i+128+128=i+256 by omega,dep] at tree
  onorm at tree
  rw [mask8,Nat.mod_eq_of_lt height] at tree
  have nonzero : r.height ≠ 0 := by omega
  rw [Nat.add_comm 96 f,msg] at tx
  have notMsg : kind s ≠ 2 := by
    intro eq
    rw [flag,ite_eq_left eq] at tx
    exact (by decide : Nat.toB256 1 ≠ Nat.toB256 0) tx
  simp only [List.set,show 128+(i+128) = i+256 by omega,dep] at a
  obtain ⟨_,rfl⟩ := decrement nonzero height a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 108) (by decide) rfl p
  onorm at a
  mem_simp at a
  simp only [List.set,show 96+(i+128) = i+224 by omega,Nat.add_comm 128 f,first,n,voteNonce,
    ite_eq_right notMsg] at a
  onorm at a
  rw [mask64,Nat.mod_eq_of_lt startBound,mask8,Nat.mod_eq_of_lt (by omega : r.height-1 < 256)] at a
  onorm at a
  obtain ⟨_,rfl,lower⟩ := subWord a
  have bound : nonce s < 2^256 := cdw_lt ..
  rw [toNat_toB256',toNat_toB256',Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : r.start < 2^256)] at lower
  rw [Nat.toB256_sub_toB256 lower bound] at p
  ow at p
  obr p with good
  have limit : 2^(r.height-1) < 2^256 := Nat.pow_lt_pow_right (by decide) (by omega)
  onorm at good
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 108) (by decide) rfl p
  onorm at a
  mem_simp at a
  simp only [List.set,show 96+(i+128) = i+224 by omega,Nat.add_comm 128 f,Nat.add_comm 160 f,
    first,n,voteNonce,lane,ite_eq_right notMsg] at a
  onorm at a
  rw [mask64,Nat.mod_eq_of_lt startBound,mask8,Nat.mod_eq_of_lt (by omega : kind s < 256)] at a
  obtain ⟨_,rfl,_⟩ := subWord a
  rw [Nat.toB256_sub_toB256 lower bound] at p
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 113) (by decide) rfl p
  onorm at a
  obtain ⟨_,rfl⟩ := twice a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 111) (by decide) rfl p
  obtain ⟨_,rfl,_⟩ := addWord a
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  onorm at p
  simp only [List.set] at p
  refine ⟨_,_,_,?_,?_,Or.inr ⟨nonzero,notMsg,lower,good,rfl⟩,p⟩
  · exact frame.scratch (by mem_disch) (by intro j lo; unfold mword; mem_simp)
  · exact (preserve frame vote (by mem_disch) (by intro j; unfold mword; mem_simp)).2

/-- With the enrollment height bound, both transaction lanes fit in the
verifier's 64-bit index field. -/
theorem index64 {idx : Nat} (hk : kind s ≤ 2) (height : r.height ≤ 64)
    (derived : r.height = 0 ∧ kind s ≠ 1 ∧ idx = 0 ∨
       r.height ≠ 0 ∧ kind s ≠ 2 ∧ r.start ≤ nonce s ∧ nonce s - r.start < 2^(r.height-1) ∧
       idx = 2*(nonce s - r.start) + kind s) : idx < 2^64 := by
  rcases derived with ⟨_,_,rfl⟩ | ⟨_,tx,_,bound,rfl⟩
  · decide
  have limit : 2^(r.height-1) ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Blanc.Lift.FlatSafeOwner.Sign
