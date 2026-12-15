import FlatV.BundleRead
import FlatV.SignMember
import FlatV.GuardReference
import Flat.Safe.Model

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000

def row (x : Part) := wordAt x.envelope 0
def lane (x : Part) := wordAt x.envelope 32
def nonce (x : Part) := wordAt x.envelope 352
def proofSize (x : Part) := wordAt x.envelope 384
def proof (x : Part) := (x.envelope.drop 416).take (proofSize x)
def evidence (x : Part) := x.envelope.drop (416+proofSize x)

/-- Only the transaction branch of SafeEnvelope.split reaches preview. -/
structure Split (x : Part) (n : Nat) : Prop where
  addressable : row x < 2^128
  transaction : lane x ≤ 1
  bound : proofSize x ≤ 32768
  fits : 416 + proofSize x ≤ x.envelope.length
  signed : nonce x = n

variable {x : Part} {s : Sevm} {b : Devm} {n i k : Nat}

private theorem window (env : Sign.Envelope s b)
    (bytes : x.envelope = s.data.sliceD (Sign.pos s) (Sign.size s) 0)
    (fit : i+k ≤ x.envelope.length) :
    (x.envelope.drop i).take k = s.data.sliceD (Sign.pos s + i) k 0 := by
  have span := env.span
  rw [bytes,sliceD_length] at fit
  rw [bytes,List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega),
    List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop,
    List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega)]

private theorem word (env : Sign.Envelope s b)
    (bytes : x.envelope = s.data.sliceD (Sign.pos s) (Sign.size s) 0)
    (fit : i+32 ≤ x.envelope.length) :
    wordAt x.envelope i = cdw s (Sign.pos s+i) := by
  rw [wordAt,List.sliceD,List.takeD_eq_take _ (by rw [List.length_drop]; omega),
    window env bytes fit,cdw]

/-- Equality of the actual bytes passed by Safe suffices. No agreement
on the decoded row, lane, nonce or proof bytes is assumed. -/
theorem split_agrees (env : Sign.Envelope s b)
    (bytes : x.envelope = s.data.sliceD (Sign.pos s) (Sign.size s) 0)
    (split : Split x n) :
    row x = Sign.row s ∧ lane x = Sign.kind s ∧ Sign.kind s ≠ 2 ∧ Sign.nonce s = n ∧
    proof x = Sign.signature s ∧
    x.envelope.drop 416 = Sign.signature s ++ evidence x := by
  have fit := split.fits
  have rowEq : row x = Sign.row s := word (i:=0) env bytes (by omega)
  have laneEq : lane x = Sign.kind s := word (i:=32) env bytes (by omega)
  have tx : Sign.kind s ≠ 2 := by rw [← laneEq]; have := split.transaction; omega
  have start : Sign.start s = 416 := ite_eq_right tx
  have signed : nonce x = Sign.nonce s := word (i:=352) env bytes (by omega)
  have size : proofSize x = Sign.proofLen s := by
    rw [Sign.proofLen,start]
    exact word (i:=384) env bytes (by omega)
  have same : proof x = Sign.signature s := by
    rw [proof,window env bytes fit,Sign.signature,Sign.proofPtr,start,size]
  refine ⟨rowEq,laneEq,tx,signed.symm.trans split.signed,same,?_⟩
  rw [← same,evidence,proof,← List.drop_drop,List.take_append_drop]

end Blanc.Lift.FlatSafeOwner.Bundle
