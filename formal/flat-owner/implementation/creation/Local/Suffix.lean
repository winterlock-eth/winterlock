import Local.Check

namespace Blanc.Lift.Init
open Jaune

variable {p q : ByteArray} {tail : Bytes}

private theorem byte_suffix (hpre : q.data.toList = p.data.toList ++ tail)
    {pc : Nat} {b : UInt8} (h : (byteAt p pc == some b) = true) :
    (byteAt q pc == some b) = true := by
  simp only [byteAt,beq_iff_eq] at *
  have len := (List.getElem?_eq_some_iff.mp h).choose
  rw [hpre,List.getElem?_append_left len,h]

private theorem bytes_suffix (hpre : q.data.toList = p.data.toList ++ tail)
    {pc : Nat} {bs : Bytes} (h : bytesAt p pc bs = true) : bytesAt q pc bs = true := by
  simp only [bytesAt,decide_eq_true_eq] at *
  have len := congrArg List.length h
  simp only [List.length_take,List.length_drop] at len
  cases bs with
  | nil => simp
  | cons b bs =>
    simp only [List.length_cons] at len
    rw [hpre,List.drop_append_of_le_length (by omega),List.take_append_of_le_length]
    · exact h
    · simp only [List.length_drop,List.length_cons]; omega

def definedTree : SFunc → Bool
  | .undefined => false
  | .next _ f | .dest f | .callNext _ f | .branchTo f _ | .pcAt _ f => definedTree f
  | .branch f g => definedTree f && definedTree g
  | _ => true

private theorem node_suffix (hpre : q.data.toList = p.data.toList ++ tail)
    (es : List Entry) (m pc : Nat) (a : List AVal) (f : SFunc)
    (ok : definedTree f = true) (h : checkNode p es m pc a f = true) :
    checkNode q es m pc a f = true := by
  induction f generalizing a pc with
  | next n f ih =>
    rw [checkNode,Bool.and_eq_true,Bool.and_eq_true] at h ⊢
    refine ⟨⟨bytes_suffix hpre h.1.1,h.1.2⟩,?_⟩
    have ch := h.2
    cases ex : absNinst n a <;> simp only [ex] at ch ⊢
    · contradiction
    exact ih _ _ ok ch
  | last l =>
    rw [checkNode.eq_def] at h ⊢
    exact byte_suffix hpre h
  | dest f ih =>
    rw [checkNode,Bool.and_eq_true] at h ⊢
    exact ⟨byte_suffix hpre h.1,ih _ _ ok h.2⟩
  | pcAt n f ih =>
    rw [checkNode,Bool.and_eq_true,Bool.and_eq_true] at h ⊢
    exact ⟨⟨bytes_suffix hpre h.1.1,h.1.2⟩,ih _ _ ok h.2⟩
  | branch f g ih jh =>
    rw [definedTree,Bool.and_eq_true] at ok
    rw [checkNode.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨⟨byte_suffix hpre h.1.1,h.1.2.imp_right (ih _ _ ok.1)⟩,h.2.imp_right (jh _ _ ok.2)⟩
  | branchTo f k ih =>
    rw [checkNode.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    simp only [Bool.and_eq_true,Bool.or_eq_true] at h ⊢
    exact ⟨⟨⟨⟨byte_suffix hpre h.1.1.1.1,h.1.1.1.2⟩,h.1.1.2⟩,h.1.2⟩,h.2.imp_right (ih _ _ ok)⟩
  | jump k =>
    rw [checkNode.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨byte_suffix hpre h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩
  | callNext k f ih =>
    rw [checkNode.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨byte_suffix hpre h.1.1.1,h.1.1.2⟩,h.1.2⟩,?_⟩
    have check := h.2
    split at check
    · split at check <;> try contradiction
      simp only [Bool.and_eq_true] at check ⊢
      exact ⟨check.1,ih _ _ ok check.2⟩
    exact check
  | ret =>
    rw [checkNode.eq_def] at h ⊢
    dsimp only at h ⊢
    split at h <;> try contradiction
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨byte_suffix hpre h.1,h.2⟩
  | undefined => contradiction

theorem Cert.check_suffix (hpre : q.data.toList = p.data.toList ++ tail)
    {c : Cert} (ok : c.all (fun e => definedTree e.2) = true) (h : Cert.check p c = true) :
    Cert.check q c = true := by
  rw [Cert.check.eq_def,Bool.and_eq_true,List.all_eq_true] at h ⊢
  exact ⟨h.1,fun e mem => node_suffix hpre _ _ _ _ _ (List.all_eq_true.mp ok e mem) (h.2 e mem)⟩

end Blanc.Lift.Init
