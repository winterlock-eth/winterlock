import FlatV.AllCases
import FlatV.AllRetire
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
and layout premises. No bound on a raw signature row is assumed. -/
structure Conditions (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (reads : Agile.Row → Scheme → Prop) : Prop where
  configure : cdw s 0 / 2^224 = Config.selector → Config.Context s b d c m e reads
  edit : cdw s 0 / 2^224 = Edit.selector → Edit.Context s b d c m e reads
  reset : cdw s 0 / 2^224 = Reset.selector → Reset.Context s b c m e reads
  retire : cdw s 0 / 2^224 = retireSelector → RetireContext s b d c m e reads
  approval : Sign.Selector s →
    c.slot = mapSlot ∧ c.chain = chainOf s ∧
    (∃ v, RepAt c (words s b) m (Sign.signer s) v) ∧
    (∀ k g, Agile.row m (Sign.signer s) = some (k,g) →
      RepAt c (words s b) m (Sign.signer s) (scheme k.key) ∧ Edit.Interprets s b e (scheme k.key)) ∧
    (∀ k g, Agile.row m (Sign.signer s) = some (k,g) →
      ∀ idx, Sign.Index s (Sign.voter s b) idx → Sign.SoundFor s b c m e k g idx)

structure Sound (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State)
    (e : Agile.Env) (reads : Agile.Row → Scheme → Prop) extends Conditions s b d c m e reads where
  bounded : Bounded m

/-- The selector determines the action, the manager hint and which
parts of the storage codec may change. The two edit signatures occupy
different ABI fields. A zero tuple identifies deletion. -/
inductive Decodes (s : Sevm) (b : Devm) (c : Codec) (m : Agile.State) :
    Agile.Action → Agile.Row → Codec → Prop where
  | configure (h : cdw s 0 / 2^224 = Config.selector) (g : Local.Group) :
      Decodes s b c m (Config.action s m g) (Config.survivor s) c
  | edit (h : cdw s 0 / 2^224 = Edit.selector) {k : Credential} {g : Local.Group}
      (found : Agile.row m (actor s) = some (k,g)) {x : Option Credential}
      (bytes : Edit.keyBytes x = Edit.editKeyBytes s) :
      Decodes s b c m (.edit m.ledger.current.base.era
        ⟨⟨(actor s).group,(actor s).id,g,(Edit.target s).group,
          .set (m.ledger.current.base.book (Edit.target s).group) (Edit.target s).id x⟩,
          Edit.bytesAt s 260,Edit.bytesAt s 292⟩)
        (Edit.survivor s) (Edit.nextCodec s c m k g x)
  | reset (h : cdw s 0 / 2^224 = Reset.selector) :
      Decodes s b c m (Reset.action s m) (Reset.heir s) (Reset.nextCodec s b c)
  | retire (h : cdw s 0 / 2^224 = retireSelector) (g : Local.Group) :
      Decodes s b c m (.edit m.ledger.current.base.era
        ⟨request s m g,(proofBytes s).map UInt8.toNat,[]⟩) (witness s) c

/-- All four mutations yield a represented model successor. Both signature
methods return the requested magic word for a counted Safe approval. The
remaining views can only reach the storage-preserving third case. -/
def Result (s : Sevm) (b d : Devm) (c : Codec) (m : Agile.State) (e : Agile.Env)
    (reads : Agile.Row → Scheme → Prop) : Prop :=
  (Rep c reads (words s b) m ∧ ∃ a r c' t, Decodes s b c m a r c' ∧
    Agile.step e (domain s) m a r = some t ∧ Rep c' reads (words s d) t ∧
    Agile.manager e t r = true ∧ Bounded t) ∨
  (Sign.Selector s ∧ d.getStor = b.getStor ∧ d.output = Sign.magic s ∧
    Sign.Envelope s b ∧ ∃ k g, Agile.row m (Sign.signer s) = some (k,g) ∧
    Sign.modelDigest s c m g = Sign.signedDigest s b ∧
    Agile.base e (domain s) m (Sign.demand s) (Sign.request s m g) = true) ∨
  (Other s ∧ d.getStor = b.getStor)

end Blanc.Lift.FlatSafeOwner.All
