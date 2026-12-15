import OwnerEvm.Norm
import Flat.Store.Model

namespace Blanc.Lift.FlatSafeOwner.Guard
open Jaune Blanc Blanc.Lift OwnerEvm Flat
set_option autoImplicit false
set_option maxHeartbeats 850000
abbrev Word := Store.Digest

/-- Solidity Link and installation block, before any interpretation as a reference event. -/
structure Link where
  context : Word
  authority : Word
  acceptance : Word
  height : Word

def word (w : Word) : Bytes := (Nat.toB256 w.val).toBytes

def readWord (bs : Bytes) : Word :=
  ⟨(Bytes.toB256 (bs.take 32)).toNat,B256.toNat_lt _⟩

def bytes (l : Link) := word l.context ++ (word l.authority ++ (word l.acceptance ++ word l.height))

def encode (ls : List Link) := ls.flatMap bytes

private def chunks : Nat → Bytes → List Link
  | 0, _ => []
  | n+1, bs => ⟨readWord bs,readWord (bs.drop 32),readWord (bs.drop 64),readWord (bs.drop 96)⟩ ::
      chunks n (bs.drop 128)

/-- Bound the byte count before decoding. Positive caps require at
least one complete link. A zero cap admits exactly the empty suffix. -/
def decode (cap : Nat) (bs : Bytes) : Option (List Link) :=
  if bs.length ≤ cap*128 ∧ bs.length%128 = 0 ∧ (cap = 0 ∨ bs.length ≠ 0) then
    some (chunks (bs.length/128) bs)
  else none

variable {cap : Nat} {bs : Bytes} {ls : List Link}

theorem word_length (w : Word) : (word w).length = 32 := B256.length_toBytes _

private theorem read_word (w : Word) (rest : Bytes) : readWord (word w ++ rest) = w := by
  apply Fin.ext
  change (Bytes.toB256 ((word w ++ rest).take 32)).toNat = w.val
  rw [List.take_left' (word_length w),word,B256.toB256_toBytes]
  exact B256.toNat_toB256_of_lt w.isLt

private theorem word_read (h : 32 ≤ bs.length) : word (readWord bs) = bs.take 32 := by
  change (Nat.toB256 (Bytes.toB256 (bs.take 32)).toNat).toBytes = bs.take 32
  have inv (w : B256) : Nat.toB256 w.toNat = w := by
    apply B256.toNat_inj
    rw [B256.toNat_toB256_of_lt (B256.toNat_lt _)]
  rw [inv,Bytes.toBytes_toB256_of_length (show (bs.take 32).length = 32 by
    rw [List.length_take,Nat.min_eq_left h])]

theorem encode_length (ls : List Link) : (encode ls).length = ls.length*128 := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    change (bytes l ++ encode rest).length = _
    simp only [List.length_append,ih,bytes,word_length,List.length_cons]
    omega

private theorem split (w : Word) (rest : Bytes) (n : Nat) :
    (word w ++ rest).drop (32+n) = rest.drop n := by
  rw [← List.drop_drop,List.drop_left' (word_length w)]

private theorem chunks_encode (ls : List Link) : chunks ls.length (encode ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    change chunks (rest.length+1) (bytes l ++ encode rest) = _
    simp only [bytes,List.append_assoc,chunks,read_word,List.drop_left' (word_length _),
      split _ _ 32,split _ _ 64,split _ _ 96,ih]

private theorem encode_chunks {n : Nat} (h : bs.length = n*128) :
    encode (chunks n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; rfl
  | succ n ih =>
    have rest := ih (bs := bs.drop 128) (by rw [List.length_drop]; omega)
    simp only [chunks,encode,List.flatMap_cons,bytes,List.append_assoc] at rest ⊢
    rw [rest,word_read (by omega),word_read (by rw [List.length_drop]; omega),
      word_read (by rw [List.length_drop]; omega),word_read (by rw [List.length_drop]; omega)]
    have cut (i : Nat) : (bs.drop i).take 32 ++ bs.drop (i+32) = bs.drop i := by
      rw [← List.drop_drop,List.take_append_drop]
    rw [cut 96,cut 64,cut 32,List.take_append_drop]

theorem decode_iff :
    decode cap bs = some ls ↔ bs = encode ls ∧ ls.length ≤ cap ∧ (cap = 0 ∨ ls ≠ []) := by
  constructor
  · unfold decode
    split
    · rename_i h
      intro eq
      cases eq
      have enc := encode_chunks (bs := bs) (n := bs.length/128) (by omega)
      have size := encode_length (chunks (bs.length/128) bs)
      rw [enc] at size
      exact ⟨enc.symm,by omega,by simp only [ne_eq,← List.length_eq_zero_iff]; omega⟩
    · intro eq; contradiction
  · rintro ⟨rfl,bound,ne⟩
    simp only [ne_eq,← List.length_eq_zero_iff] at ne
    unfold decode
    rw [encode_length,ite_eq_left (by omega),show ls.length*128/128 = ls.length by omega,chunks_encode]

end Blanc.Lift.FlatSafeOwner.Guard
