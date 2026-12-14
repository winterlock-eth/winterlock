import FlatV.RetireFront
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The issuer check and verifier must return. This prefix extracts
the issuer-group restriction and the unchanged storage before retirement. -/
theorem beforeWrites {s : Sevm} {b d : Devm} {M : Mem} {G : Nat}
    {a l ptr t : B256} {S : List B256} {group signer : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (hg : group < 2^64) (hs : signer < 2^128)
    (run : SFunc.Run prog s (St b (a :: l :: ptr :: Nat.toB256 group :: Nat.toB256 signer :: t :: S) M G)
      t_109a_c57 (.returned d)) :
    signer / 2^64 ≠ group ∧
    ∃ b' g, b'.getStor = b.getStor ∧
      SFunc.RunCut prog s [] (St b' (a :: l :: ptr :: Nat.toB256 group :: Nat.toB256 signer :: t :: S)
        b'.memory g) t_1125_c57 (.done (.returned d)) := by
  have p := run.cut
  ow at p
  obtain ⟨b1,Y,_,h1,len,p⟩ := skipRead (k := 89) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  ow at p
  obr p with different
  constructor
  · onorm at different
    simp only [Nat.and_comm 340282366920938463463374607431768211455,
      Nat.and_comm 18446744073709551615, and128, and_64, Nat.reducePow] at different hg hs ⊢
    omega
  ow at p
  obtain ⟨b2,Y,_,h2,len,p⟩ := skipRead (k := 74) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons rfl .nil)) p
  change Y.length = 1 at len
  obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨b3,Y,_,h3,len,p⟩ := skipRead (k := 70) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons rfl .nil))) p
  change Y.length = 1 at len
  obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
  ow at p
  obtain ⟨b4,Y,g,h4,len,p⟩ := skipRead (k := 91) fork (by decide) rfl rfl
    (by exact .cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))))) p
  change Y.length = 0 at len
  obtain rfl := List.length_eq_zero_iff.mp len
  exact ⟨b4,g,h4.trans (h3.trans (h2.trans h1)),p⟩

end Blanc.Lift.FlatSafeOwner
