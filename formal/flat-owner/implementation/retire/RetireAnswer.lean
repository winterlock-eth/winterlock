import FlatV.RetireDecode
import FlatV.RowMemory
import FlatV.BoolReturn
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

private def callTail : SFunc :=
  .next (.exec .staticcall) (.next (.push [0x01] (by decide)) (.next (.push [] (by decide))
  (.next (.reg .mload) (.next (.reg .eq) (.next (.push [0x20] (by decide))
  (.next (.reg .returndatasize) (.next (.reg .eq) (.next (.reg .and) (.next (.reg (.dup 1))
  (.next (.reg .and) (.next (.reg (.swap 3)) (.next (.reg .pop) (.next (.reg .pop)
  (.next (.reg .pop) (.next (.reg .pop) t_3060_c62)))))))))))))))

theorem getStor_of_state {a b : Devm} (h : a.state = b.state) : a.getStor = b.getStor := by
  unfold Devm.getStor Devm.getAcct
  rw [h]

theorem getCode_of_state {a b : Devm} (h : a.state = b.state) (x : Adr) : a.getCode x = b.getCode x := by
  unfold Devm.getCode Devm.getAcct
  rw [h]

private theorem call_answer {adapter ptr len x y z a₁ a₂ a₃ a₄ a₅ a₆ a₇ : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 3000000 :: adapter :: ptr :: len :: Nat.toB256 0 :: Nat.toB256 32 ::
      x :: y :: z :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: a₇ :: tag :: S) M G)
      callTail (.done (.returned d))) (ok : Good d) :
    StaticAnswered s b adapter.toAdr (M.read ptr.toNat len.toNat).1 (toU8 (be 32 1)) ∧
      (∀ f n, Room M f n → Room d.memory f n ∧ Keeps M d.memory f) ∧ d.getStor = b.getStor ∧
      (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) := by
  have p := run
  ocall p with u flag out post size answered code
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  cases eq
  have n := ok.ne (St.stack ..)
  have both {f v : B256} (h : f &&& v ≠ 0) : f ≠ 0 ∧ v ≠ 0 := by
    constructor
    · rintro rfl
      apply h
      rw [← toB256_toNat v]
      onorm
      simp
    · rintro rfl
      apply h
      rw [← toB256_toNat f]
      onorm
      simp
  obtain ⟨yes,pair⟩ := both n
  obtain ⟨count,word⟩ := eqCheck_and_ne_zero pair
  rw [post.returnData] at count
  have full : out.length = 32 := out_length size (by decide) count
  onorm at word
  rw [List.take_of_length_le (Nat.le_of_eq full)] at word
  rw [show 32 = out.length from full.symm, Blanc.Mem.read_write_zero _ (by aesop)] at word
  have result := answered (post.flag.resolve_left yes)
  rw [word_out full word] at result
  refine ⟨result,?_,by funext a; exact post.stor a,code⟩
  rintro f n ⟨wf,fp,lo,hi⟩
  rw [St.memory]
  onorm
  refine ⟨⟨by mem_disch,?_,lo,hi⟩,?_⟩
  · mem_simp
    exact fp
  intro i l h
  unfold mword
  mem_simp

/-- The wrapper writes the ABI selector over the first four bytes. -/
def prepareCall (m : Mem) (endPtr : B256) : Bytes × Mem :=
  let p := (m.read 64 32).1
  let m := (m.read 64 32).2
  let base := p.toB256
  let m := (m.write base.toNat (endPtr - base + Nat.toB256 (2^256-32)).toBytes).write 64 endPtr.toBytes
  let start := (base + Nat.toB256 32).toNat
  let first := (m.read start 32).1
  let m := (m.read start 32).2
  let word := Nat.toB256 (0x4cb63b89 * 2^224) ||| (Nat.toB256 (2^224-1) &&& first.toB256)
  let m := m.write start word.toBytes
  let len := (m.read base.toNat 32).1
  let m := (m.read base.toNat 32).2
  ((m.read start len.toB256.toNat).1,m)

def wire (m : Mem) (endPtr : B256) := (prepareCall m endPtr).1
def callImage (m : Mem) (endPtr : B256) := (prepareCall m endPtr).2

theorem verifier_answer {endPtr adapter data unused a₁ a₂ a₃ a₄ a₅ a₆ a₇ : B256}
    (fork : CoveredFork s.benvStat.fork)
    (run : SFunc.RunCut prog s [] (St b (endPtr :: data :: adapter :: unused :: a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: a₇ :: tag :: S) M G)
      t_2fc8_c61 (.done (.returned d))) (ok : Good d) :
    StaticAnswered s b adapter.toAdr (wire M endPtr) (toU8 (be 32 1)) ∧
      (∀ f n, Room (callImage M endPtr) f n → Room d.memory f n ∧ Keeps (callImage M endPtr) d.memory f) ∧
      d.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) := by
  have p := run
  ow at p
  have ans := call_answer fork p ok
  onorm at ans
  exact ans

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.verifier_answer
