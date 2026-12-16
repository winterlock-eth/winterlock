import FlatV.RegistryAll
import FlatV.TraceD6

namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {s : Sevm} {b d : Devm} {c : Codec} {m : Agile.State} {e : Agile.Env}
  {reads : Agile.Row → Scheme → Prop} {r : Agile.Row} {v : Scheme}

/-- The gate admits a profile in the current era (so its status word is nonzero) or the
genesis built-in in era one, whose profile comes from code. -/
theorem Registry.binding (reg : Registry s b reads) (read : reads r v)
    (gate : Gate s b (Agile.ident v)) :
    profileHash (profileWord (words s b) (Agile.ident v)) = Agile.ident v := by
  rcases gate.admitted with era | ⟨_,genesis⟩
  · apply reg.registered _ _ read
    unfold words
    rw [era]
    exact Nat.ne_of_gt (eraWord_pos _).1
  · rw [genesis]
    unfold profileWord
    rw [ite_eq_left (by decide : builtinCode lsfId ≠ 0)]
    exact Config.builtin_hash _ (by decide)

/-- Only the environment's digest and live-code observation laws remain.
The registry supplies the identity of this admitted profile. -/
theorem Registry.interprets (reg : Registry s b reads) (read : reads r v)
    (gate : Gate s b (Agile.ident v)) (hash : c.slot = mapSlot)
    (digest : let p := profileDescriptor (profileOf c (words s b) (Agile.ident v))
              e.digest p = descriptorHash p)
    (observe : ∀ (u : Devm), u.getStor = b.getStor →
      ObservedMatches u (Agile.ident v) (profileOf c (words s b) (Agile.ident v)) →
      e.observe v = observeProfile u (Agile.ident v) (profileOf c (words s b) (Agile.ident v))) :
    Sign.Interprets s b c e v := by
  refine ⟨?_,digest,observe⟩
  have pw : profileOf c (words s b) (Agile.ident v) = profileWord (words s b) (Agile.ident v) :=
    (profileWord_eq hash b _ _).symm
  rw [pw]
  exact reg.binding read gate

/-- Both successful signature methods supply the gate and identify a
registered descriptor for the voter selected by the actual envelope. -/
theorem Registry.voter (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (sel : Sign.Selector s) (run : Exec 0 s b (.ok d))
    (hash : c.slot = mapSlot) (chain : c.chain = chainOf s) (genesis : GenesisOf s b c)
    (reg : Registry s b reads) (rep : Rep c reads (words s b) m) (bounded : All.Bounded m)
    (src : ∃ v, reads (Sign.signer s) v)
    (profile : ∀ k g, Agile.row m (Sign.signer s) = some (k,g) → reads (Sign.signer s) (scheme k.key)) :
    let id := (Sign.voter s b).id
    Gate s b id ∧ profileHash (profileWord (words s b) id) = id := by
  obtain ⟨v,read⟩ := src
  have row := rep _ _ read
  have height := bounded.voter image fresh fork sel run hash chain genesis ⟨v,row⟩
  obtain ⟨env,_,_,auth,_,_,_,a,same,kept,gate,_⟩ := Sign.signed image fresh fork sel run height
  obtain ⟨k,g,found,old,_⟩ := Sign.prior hash chain genesis env.row row auth
  obtain ⟨hrow,_⟩ := Sign.voter_keep genesis same kept
  rw [hrow] at gate
  have gb := (Gate.storage same _).mp gate
  dsimp only
  refine ⟨gb,?_⟩
  rw [old.profile] at gb ⊢
  exact reg.binding (profile k g found) gb

end Blanc.Lift.FlatSafeOwner
