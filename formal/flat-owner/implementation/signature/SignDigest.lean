import FlatV.SignDomain
import FlatV.SignSlice

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm Edit
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private theorem tx_hash (s : Sevm) :
    eip712 (chainOf s) (account s)
      (kec (toU8 (be 32 SAFE_TX_TYPEHASH) ++ s.data.sliceD (pos s+64) 320 0)) =
      envelopeHash s false := by
  have split : s.data.sliceD (pos s+64) 320 0 = s.data.sliceD (pos s+64) 288 0 ++
      s.data.sliceD (pos s+352) 32 0 := by
    rw [show (320 : Nat) = 288 + 32 by decide,slice_split,Nat.add_assoc]
  have last : s.data.sliceD (pos s+352) 32 0 = toU8 (be 32 (nonce s)) := by
    have h := eq_be_toNat (s.data.sliceD (pos s+352) 32 0)
    rw [sliceD_length] at h
    exact h
  simp only [envelopeHash,Bool.false_eq_true,↓reduceIte,safeTxHash,split,last,
    ← kec_toU8,toU8_append,toU8_map,List.append_assoc]

private theorem zeroFlag {m : Bool} (h : Nat.toB256 (if m then 1 else 0) = 0) : m = false := by
  cases m
  · rfl
  exact False.elim ((by decide : Nat.toB256 1 ≠ 0) h)

private theorem messageFlag {m : Bool} (h : Nat.toB256 (if m then 1 else 0) ≠ 0) : m = true := by
  cases m
  · exact False.elim (h rfl)
  rfl

theorem digest {message : Bool} (room : Room M 128 610) (hp : pos s < 2^65) (_hs : size s < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 (size s) :: Nat.toB256 (pos s) ::
      Nat.toB256 (if message then 1 else 0) :: Nat.toB256 (account s) :: tag :: S) M G)
      t_2436_c146 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (envelopeHash s message) :: S) m gas ∧
      Room m (if message then 450 else 738) 1000000 := by
  obtain ⟨_,_,⟨wf,fp,_,_⟩,p⟩ := domain room run
  rcases ric_branch p with ⟨zero,_,p⟩ | ⟨msg,_,p⟩
  · ow at p
    obtain ⟨_,_,a,p⟩ := call (k := 109) (by decide) rfl p
    obtain ⟨_,rfl,_,_⟩ := cutSlice a
    ow at p
    onorm at p
    rw [fp] at p
    onorm at p
    obtain ⟨_,_,a,p⟩ := call (k := 157) (by decide) rfl p
    have q := a.cut
    ow at q
    onorm at q
    obtain ⟨_,eq⟩ := ric_ret q
    cases eq
    ow at p
    okec at p
    ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    onorm at p
    mem_simp at p
    rw [fp] at p
    onorm at p
    mem_simp at p
    onorm at p
    mem_simp at p
    have tx := zeroFlag zero
    rw [tx]
    have res := hash712 (n := 1000000) (f := 640) (p := p) ⟨by mem_disch,by mem_simp; decide,by decide,by decide⟩
    rw [← tx_hash]
    simp only [eip712,SAFE_TX_TYPEHASH,Bool.false_eq_true,↓reduceIte]
    exact res
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 109) (by decide) rfl p
  obtain ⟨_,rfl,_,_⟩ := cutSlice a
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 110) (by decide) rfl p
  obtain ⟨_,rfl⟩ := loadWord a
  ow at p
  okec at p
  onorm at p
  simp only [fp] at p
  onorm at p
  simp (disch := mem_disch) only [read_snd,read_extend,read_write_disj,fp] at p
  onorm at p
  mem_simp at p
  onorm at p
  mem_simp at p
  have yes := messageFlag msg
  rw [yes]
  simp only [← toU8_append,kec_toU8] at p
  have res := hash712 (n := 1000000) (f := 352) (p := p) ⟨by mem_disch,by mem_simp,by decide,by decide⟩
  simp only [envelopeHash,↓reduceIte,safeMessageHash,eip712,SAFE_MSG_TYPEHASH]
  exact res
end Blanc.Lift.FlatSafeOwner.Sign
