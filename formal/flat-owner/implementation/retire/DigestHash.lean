import FlatV.RowEra

/-! The owner's domain (`_domainOf`) and the hashed statement words, over the
exact memory windows used by the compiled helpers. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Resolve reads of the free-memory pointer: rewrite with its known value
and read through the writes the helper made since. -/
syntax "freeptr " ident " at " ident : tactic

macro_rules
  | `(tactic| freeptr $fp:ident at $h:ident) =>
    `(tactic| repeat (first
        | (simp only [$fp:ident] at $h:ident; try onorm at $h:ident)
        | (mem_simp at $h:ident; try onorm at $h:ident)))

/-- Normalize a walked run: rewrite with the given facts, read through writes,
and normalize words, until nothing changes. -/
syntax "mnorm " "[" Lean.Parser.Tactic.simpLemma,* "]" " at " ident : tactic

macro_rules
  | `(tactic| mnorm [$hs,*] at $h:ident) =>
    `(tactic| repeat (first
        | (simp only [$hs,*, Nat.add_assoc, Nat.reduceAdd] at $h:ident)
        | (mem_simp at $h:ident)
        | (onorm at $h:ident)))

theorem encLen (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    (2^256 + (2^256 + (k + g) - g) % 2^256 - 32) % 2^256 = k - 32 := by omega

theorem encWord (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    Nat.toB256 (2^256 + (2^256 + (k + g) - g) % 2^256 - 32) = Nat.toB256 (k - 32) := by
  rw [← toB256_mod, encLen g k hk hk2]

theorem encLen' (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    (2^256 + (2^256 + (g + k) - g) % 2^256 - 32) % 2^256 = k - 32 := by omega

theorem encWord' (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    Nat.toB256 (2^256 + (2^256 + (g + k) - g) % 2^256 - 32) = Nat.toB256 (k - 32) := by
  rw [← toB256_mod, encLen' g k hk hk2]

theorem encLenNeg (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    (2^256 + (g + k) - g + (2^256 - 32)) % 2^256 = k - 32 := by omega

theorem encWordNeg (g k : Nat) (hk : 32 ≤ k) (hk2 : k < 2^256) :
    Nat.toB256 (2^256 + (g + k) - g + (2^256 - 32)) = Nat.toB256 (k - 32) := by
  rw [← toB256_mod, encLenNeg g k hk hk2]

/-- The length of an `abi.encode` whose end is `k` bytes past its start `g`. -/
syntax "enclen " term:max term:max " at " ident : tactic

macro_rules
  | `(tactic| enclen $g $k at $h:ident) =>
    `(tactic| (have l1 := encLen $g $k (by decide) (by decide)
               have l2 := encWord $g $k (by decide) (by decide)
               have l3 := encLen' $g $k (by decide) (by decide)
               have l4 := encWord' $g $k (by decide) (by decide)
               have l5 := encLenNeg $g $k (by decide) (by decide)
               have l6 := encWordNeg $g $k (by decide) (by decide)
               simp only [Nat.reducePow, Nat.reduceSub] at l1 l2 l3 l4 l5 l6
               simp only [l1, l2, l3, l4, l5, l6] at $h:ident
               clear l1 l2 l3 l4 l5 l6))

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem read320 (m : Mem) (i : Nat) :
    (m.read i 320).1 = (m.read i 32).1 ++ (m.read (i+32) 288).1 := read_split m i 32 288

def domainWord (s : Sevm) (plan : Nat) :=
  Hk (be 32 0xd2694cd36849ef46896d4701de31dd9b8832ce82e063e9fb0b76e5e65ecd4fac ++
    be 32 (chainOf s) ++ be 32 (ownerOf s) ++ be 32 plan)

/-- The length word of an `abi.encode` of `k` bytes at the free pointer `f`. -/
theorem encLength (f k : Nat) (hk : k + 32 < 2^256) :
    Nat.toB256 (2^256 + (2^256 + (k + 32 + f) - f) % 2^256 - 32) = Nat.toB256 k := by
  rw [show 2^256 + (2^256 + (k + 32 + f) - f) % 2^256 - 32 = 2^256 + k by omega, ← toB256_mod]
  congr 1
  omega

/-- `_domainOf(plan)`. -/
theorem domainOfRun {plan f n : Nat} (room : Room M f (160+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 plan :: tag :: S) M G) t_3880_c203 (.returned d)) :
    ∃ m g, Room m (f+160) n ∧ Keeps M m f ∧
      d = St b (Nat.toB256 (domainWord s (plan % 2^256)) :: S) m g := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
  ow at p
  okec at p
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  onorm at eq
  simp only [fp] at eq
  onorm at eq
  mem_simp at eq
  simp only [fp] at eq
  onorm at eq
  have sz := encLength f 128 (by decide)
  simp only [Nat.reducePow, Nat.reduceAdd] at sz
  simp only [sz, List.set] at eq
  mem_simp at eq
  onorm at eq
  simp only [Nat.add_comm 32 f] at eq
  simp (disch := mem_disch) only [read128, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at eq
  cases eq
  refine ⟨_,gas,⟨by mem_disch,?_,by omega,by omega⟩,?_,St.congrStack ?_⟩
  · mem_simp
    rw [Nat.add_comm]
  · intro i a h
    unfold mword
    mem_simp
  · unfold domainWord
    rw [show (2:Nat)^256 = 256^32 by rfl, be_mod]

end Blanc.Lift.FlatSafeOwner
