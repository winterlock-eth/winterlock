import FlatV.SignLeaf
import FlatV.D6Adapter

namespace Blanc.Lift.FlatSafeOwner.Sign
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {s : Sevm} {b d : Devm}

/-- Both runtimes are pinned in the world that answered the owner's call.
A valid D6 response implies a transaction lane and an in-range leaf of
the selected tree, even without assuming that this row is a tree. -/
def D6Check (s : Sevm) (b : Devm) : Prop :=
  let r := voter s b
  let p := evmProfile s b r.id
  ∃ idx after, after.getStor = b.getStor ∧ ProfileMatches after p ∧
    StaticAnswered s after (Nat.toB256 p.adapter).toAdr
      (adapterInputAt p r.material (signedDigest s b) idx r.height (signature s)) (toU8 (be 32 1)) ∧
    (D6Pins s after p →
      D6Valid p r.material (signedDigest s b) idx r.height (signature s) ∧
      AcceptedLeaf s b idx ∧ nonce s + 1 < 2^256 ∧
      ∃ call, call.getStor = b.getStor ∧ NonceReply s call)

theorem signed_d6
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height ≤ 64) (run : Exec 0 s b (.ok d)) : D6Check s b := by
  obtain ⟨env,_,_,_,idx,width,rule,answer⟩ := signed image fresh fork sel run height
  obtain ⟨gate,after,same,matched,reply⟩ := answer
  refine ⟨idx,after,same,matched,reply,?_⟩
  intro pins
  have material : (voter s b).material < 2^256 := by
    simp only [voter,lookupData]
    split_ifs
    · exact sto_lt ..
    all_goals decide
  have limit : (signature s).length ≤ 32768 := by
    rw [signature,sliceD_length]
    exact env.limit
  have valid := adapter_d6_verify fork pins (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    material (show signedDigest s b < 2^256 from Hk_lt _) width (widths s b).1 limit reply
  rcases rule with ⟨zero,_⟩ | ⟨_,tx,lo,hi,eq⟩
  · exact (Nat.ne_of_gt valid.2.1 zero).elim
  exact ⟨valid,⟨by have := env.kind; omega,lo,hi,eq,width,gate,after,same,matched,reply⟩,
    env.nonceCheck tx⟩

/-- With both runtimes pinned for every matching reply, successful
validation verifies the leaf determined by the Safe nonce and lane. -/
theorem signed_d6_pinned (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Selector s)
    (height : (voter s b).height ≤ 64) (run : Exec 0 s b (.ok d))
    (pins : let r := voter s b
            let p := evmProfile s b r.id
            ∀ (idx : Nat) (after : Devm), after.getStor = b.getStor → ProfileMatches after p →
              StaticAnswered s after (Nat.toB256 p.adapter).toAdr
                (adapterInputAt p r.material (signedDigest s b) idx r.height (signature s))
                (toU8 (be 32 1)) → D6Pins s after p) :
    let r := voter s b
    let idx := 2*(nonce s - r.start) + kind s
    D6Valid (evmProfile s b r.id) r.material (signedDigest s b) idx r.height (signature s) ∧
      AcceptedLeaf s b idx ∧ nonce s + 1 < 2^256 ∧
      ∃ call, call.getStor = b.getStor ∧ NonceReply s call := by
  obtain ⟨idx,after,same,matched,reply,check⟩ := signed_d6 image fresh fork sel height run
  have result := check (pins idx after same matched reply)
  rw [result.2.1.equation] at result
  exact result

end Blanc.Lift.FlatSafeOwner.Sign
