import FlatV.RegistryAll
import FlatV.TraceD6

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

theorem Registry.binding (reg : Registry s b reads) (read : reads r v)
    (gate : Gate s b (Agile.ident v)) :
    profileHash (evmProfile s b (Agile.ident v)) = Agile.ident v := by
  apply reg.registered _ _ read
  have nz := reg.live
  simp only [era,Field.read,Nat.reduceMul,Nat.reducePow,Nat.div_one] at nz
  exact gate.admitted.trans_ne nz

/-- Only the environment's digest and live-code observation laws remain.
The registry supplies the identity of this admitted profile. -/
theorem Registry.interprets (reg : Registry s b reads) (read : reads r v)
    (gate : Gate s b (Agile.ident v))
    (digest : let p := profileDescriptor (evmProfile s b (Agile.ident v))
              e.digest p = descriptorHash p)
    (observe : ∀ (u : Devm), u.getStor = b.getStor → ProfileMatches u (evmProfile s b (Agile.ident v)) →
      e.observe v = observeProfile u (evmProfile s b (Agile.ident v))) :
    Edit.Interprets s b e v :=
  ⟨reg.binding read gate,digest,observe⟩

/-- Both successful signature methods supply the gate and identify a
registered descriptor for the voter selected by the actual envelope. -/
theorem Registry.voter (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Sign.Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s)
    (reg : Registry s b reads) (rep : Rep c reads (words s b) m) (bounded : All.Bounded m)
    (src : ∃ v, reads (Sign.signer s) v)
    (profile : ∀ k g, Agile.row m (Sign.signer s) = some (k,g) → reads (Sign.signer s) (scheme k.key)) :
    let id := (Sign.voter s b).id
    Gate s b id ∧ profileHash (evmProfile s b id) = id := by
  obtain ⟨v,read⟩ := src
  have row := rep _ _ read
  have height := bounded.voter image fresh fork sel run hash chain ⟨v,row⟩
  obtain ⟨_,_,_,auth,_,_,_,gate,_⟩ := Sign.signed image fresh fork sel run height
  obtain ⟨k,g,found,old,_⟩ := Sign.prior hash chain row auth
  dsimp only
  refine ⟨gate,?_⟩
  rw [old.profile] at gate ⊢
  exact reg.binding (profile k g found) gate

end Blanc.Lift.FlatSafeOwner
