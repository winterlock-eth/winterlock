import FlatV.AllCases
import FlatV.AllHeight
import FlatV.ResetBridge
import FlatV.SignBridge
import FlatV.ConfigBridge
import FlatV.EditBridge

namespace Blanc.Lift.FlatSafeOwner.All
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage Flat.Policy
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Only the method selected by the input needs its interpretation
and layout premises. No bound on a raw signature row is assumed.
Configuration and reset check a profile on a state `u` after a verifier
call, which keeps the entry's storage and every nonempty code; their
conditions are required for every such state. Approvals use the oracle
`e.votes`, which never accepts a management statement. Edit and reset use
edit's history heads (`c.head = Edit.historyHead`); reset's genesis head and
post-reset heads follow from them. -/
structure Conditions (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  configure : cdw s 0 / 2^224 = Config.selector →
    ∀ (i : Inspection s b (actor s)) (j : Inspection s d (Config.survivor s)) (u : Devm),
      u.getStor = b.getStor → (∀ x, (b.getCode x).toList ≠ [] → u.getCode x = b.getCode x) →
      Config.Context s b d i j u c m e reads
  edit : cdw s 0 / 2^224 = Edit.selector → ∀ o : Devm, Edit.Alike o b → Edit.Context s b d o c m e reads
  reset : cdw s 0 / 2^224 = Reset.selector → ∀ u : Devm, Reset.Observed b u →
    Reset.HistoryContext s b u c m e reads
  retire : cdw s 0 / 2^224 = retireSelector → RetireContext s b d c m e reads
  approval : Sign.Selector s →
    c.slot = mapSlot ∧ c.chain = chainOf s ∧ GenesisOf s b c ∧
    (∃ v, RepAt c (words s b) m (Sign.signer s) v) ∧
    (∀ k g, Agile.row m (Sign.signer s) = some (k,g) →
      RepAt c (words s b) m (Sign.signer s) (scheme k.key) ∧ Sign.Interprets s b c e.votes (scheme k.key)) ∧
    (∀ k g, Agile.row m (Sign.signer s) = some (k,g) →
      ∀ idx, Sign.Index s (Sign.voter s b) idx → Sign.SoundFor s b c m e.votes k g idx)

structure Sound (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Deadline.Env) (reads : Agile.Row → Scheme → Prop) extends Conditions s b d c m e reads where
  bounded : Bounded m

/-- The selector determines the action with its signed deadlines, the manager
hint and which parts of the storage codec may change. The two edit signatures
occupy different ABI fields; the grant's deadline covers both. A zero tuple
identifies deletion. -/
inductive Decodes (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) :
    Deadline.Action → Agile.Row → Codec → Prop where
  | configure (h : cdw s 0 / 2^224 = Config.selector) (g : Local.Group) :
      Decodes s b c m (Config.action s m g) (Config.survivor s) c
  | edit (h : cdw s 0 / 2^224 = Edit.selector) {k : Credential} {g : Local.Group}
      (found : Agile.row m (actor s) = some (k,g)) {x : Option Credential}
      (bytes : Edit.keyBytes x = Edit.editKeyBytes s) :
      Decodes s b c m (.edit m.ledger.current.base.era
        ⟨(actor s).group,(actor s).id,g,(Edit.target s).group,
          .set (m.ledger.current.base.book (Edit.target s).group) (Edit.target s).id x⟩
        ⟨Edit.grantDeadline s,(Edit.grantBytes s).map UInt8.toNat⟩ (Edit.bytesAt s 292))
        (Edit.survivor s) (Edit.nextCodec s c m k g x)
  | reset (h : cdw s 0 / 2^224 = Reset.selector) :
      Decodes s b c m (Reset.action s m) (Reset.heir s) (Reset.nextCodec s b c)
  | retire (h : cdw s 0 / 2^224 = retireSelector) (g : Local.Group) :
      Decodes s b c m (action s m g) (witness s) c

/-- All four mutations yield a represented model successor: the deadline
model's step at the block's time with the decoded action, so every signed
deadline of the call is at least the block time. Both signature methods
return the requested magic word for a counted Safe approval. The remaining
views can only reach the storage-preserving third case. -/
def Result (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Deadline.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop :=
  (Rep c reads (words s b) m ∧ ∃ a r c' t, Decodes s b c m a r c' ∧
    Deadline.step e (domain s) s.benvStat.time.toNat m a r = some t ∧ Rep c' reads (words s d) t ∧
    Agile.manager e.votes t r = true ∧ Bounded t) ∨
  (Sign.Selector s ∧ d.getStor = b.getStor ∧ d.output = Sign.magic s ∧
    Sign.Envelope s b ∧ ∃ k g, Agile.row m (Sign.signer s) = some (k,g) ∧
    Sign.modelDigest s c m g = Sign.signedDigest s b ∧
    Agile.base e.votes (domain s) m (Sign.demand s) (Sign.request s m g) = true) ∨
  (Other s ∧ d.getStor = b.getStor)

end Blanc.Lift.FlatSafeOwner.All
