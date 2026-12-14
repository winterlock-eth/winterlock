import FlatV.SignProof

/-! The two transaction kinds select different indices at each nonce.
For a fixed start, the same nonce and kind select the same index even
for different digests or on different chains. The statement concerns
numeric indices at the verifier. It gives no guarantee of secret custody
or single use by an off-chain signer. -/
namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false

variable {s t : Sevm} {b c d e : Devm}

structure AcceptedLeaf (s : Sevm) (b : Devm) (idx : Nat) : Prop where
  tx : kind s < 2
  lower : (voter s b).start ≤ nonce s
  upper : nonce s - (voter s b).start < 2^((voter s b).height-1)
  equation : idx = 2*(nonce s - (voter s b).start) + kind s
  width : idx < 2^64
  accepted : Accepted s b idx

theorem signed_leaf (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (tree : (voter s b).height ≠ 0) (height : (voter s b).height ≤ 64) :
    ∃ idx, AcceptedLeaf s b idx := by
  obtain ⟨env,_,_,_,idx,width,rule,answer⟩ := signed image fresh fork sel run height
  rcases rule with ⟨zero,_⟩ | ⟨_,tx,lower,upper,eq⟩
  · exact (tree zero).elim
  exact ⟨idx,by have := env.kind; omega,lower,upper,eq,width,answer⟩

theorem AcceptedLeaf.eq_iff {i j : Nat} (a : AcceptedLeaf s b i) (z : AcceptedLeaf t c j)
    (same : (voter s b).start = (voter t c).start) :
    i = j ↔ nonce s = nonce t ∧ kind s = kind t := by
  obtain ⟨kindA,startA,_,indexA,_,_⟩ := a
  obtain ⟨kindZ,startZ,_,indexZ,_,_⟩ := z
  omega

/-- Two successful runtime calls with a common stored start. No relationship
between their transaction digests, senders or signing devices is assumed. -/
theorem leaf_unique
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s) (run : Exec 0 s b (.ok d))
    (tree : (voter s b).height ≠ 0) (height : (voter s b).height ≤ 64)
    (image' : t.code = code) (fresh' : Exec.FreshEntry t c)
    (fork' : CoveredFork t.benvStat.fork) (sel' : Selector t) (run' : Exec 0 t c (.ok e))
    (tree' : (voter t c).height ≠ 0) (height' : (voter t c).height ≤ 64)
    (same : (voter s b).start = (voter t c).start) :
    ∃ i j, AcceptedLeaf s b i ∧ AcceptedLeaf t c j ∧
      (i = j ↔ nonce s = nonce t ∧ kind s = kind t) := by
  obtain ⟨i,a⟩ := signed_leaf image fresh fork sel run tree height
  obtain ⟨j,z⟩ := signed_leaf image' fresh' fork' sel' run' tree' height'
  exact ⟨i,j,a,z,a.eq_iff z same⟩

end Blanc.Lift.FlatSafeOwner.Sign
