import FlatV.BundleEnvelope
import FlatV.BundleRow

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 850000

inductive Release where
  | v141
  | v150

inductive Runtime where
  | direct
  | member

def Runtime.image : Runtime → ByteArray
  | .direct => FlatSafeOwner.code
  | .member => FlatProxy.runtime

/-- The state before and after the implementation call, then at rowAt.
For members the first two states belong to the delegated frame. -/
structure Observation where
  s : Sevm
  before : Devm
  after : Devm
  seen : Devm
  codec : Codec
  model : Agile.State
  env : Agile.Env
  actualCode : ByteArray
  rowAt : Nat → Live

structure Session where
  version : Release
  tx : Safe.Tx
  digest : Safe.Tx → Nat
  owners : List Nat
  threshold : Nat
  pin : Runtime
  allow : Guard.Allow
  cap : Nat
  observe : Nat → Observation

def group (o : Observation) : Local.Group :=
  ((Agile.row o.model (Sign.signer o.s)).map Prod.snd).getD ⟨0,[]⟩

def vote (w : Session) (x : Part) : Safe.Vote :=
  let o := w.observe x.owner
  ⟨x.owner,(Sign.signer o.s).group,group o,Sign.query o.s (group o)⟩

def demand (w : Session) (tx : Safe.Tx) : Agile.Demand :=
  ⟨tx.account,some tx.nonce,w.digest tx⟩

def rules (w : Session) : Safe.Rules :=
  ⟨w.tx.account,w.owners,w.threshold,w.digest,fun tx v =>
    let o := w.observe v.owner
    Agile.base o.env ⟨v.owner,tx.account.chain⟩ o.model (demand w tx)
      ⟨o.model.ledger.current.base.era,v.group,v.stamp,v.query⟩⟩

/-- Both releases bind the same transaction hash. The legacy selector
passes the 66-byte EIP-712 preimage, the other passes its digest. -/
def dispatched (v : Release) (s : Sevm) (h : Nat) : Prop :=
  match v with
  | .v141 => cdw s 0 / 2^224 = 0x20c13b0b ∧
      kec (s.data.sliceD (Edit.slicePtr s 4).toNat 66 0) = h
  | .v150 => cdw s 0 / 2^224 = 0x1626ba7e ∧ cdw s 4 = h

theorem dispatch {v : Release} {s : Sevm} {h : Nat} (ok : dispatched v s h) :
    Sign.Selector s ∧ Sign.asked s = h := by
  cases v with
  | v141 =>
    obtain ⟨sel,hash⟩ := ok
    exact ⟨Or.inr sel,by rw [Sign.asked,ite_eq_right (by omega)]; exact hash⟩
  | v150 =>
    obtain ⟨sel,hash⟩ := ok
    exact ⟨Or.inl sel,by rw [Sign.asked,ite_eq_left sel]; exact hash⟩

/-- Explicit external call boundary. Once the counted owner matches the
pin, a successful contract signature must come from this implementation
run in the owner's domain. For a member this includes the delegated call. -/
structure Called (w : Session) (x : Part) (o : Observation) : Prop where
  target : ownerOf o.s = x.owner
  caller : Sign.wallet o.s = w.tx.account
  input : x.envelope = o.s.data.sliceD (Sign.pos o.s) (Sign.size o.s) 0
  selector : dispatched w.version o.s (w.digest w.tx)
  run : o.actualCode = w.pin.image →
    o.s.code = FlatSafeOwner.code ∧ CoveredFork o.s.benvStat.fork ∧
    Exec.FreshEntry o.s o.before ∧ Nonempty (Exec 0 o.s o.before (.ok o.after)) ∧
    Sign.Context o.s o.before o.codec o.model o.env

/-- Safe semantics on the contract-only projection. Neither a canonical
dynamic layout nor an empty trailer is assumed. -/
structure Accepted (w : Session) (bs : Bytes) : Prop where
  positive : 0 < w.threshold
  checked : ∀ xs, safeParts bs (65*w.threshold) w.threshold 0 = some xs →
    (xs.map Part.owner).Pairwise (· < ·) ∧
    ∀ x ∈ xs, w.owners.contains x.owner = true ∧ Called w x (w.observe x.owner)

/-- The guard checks runtime and envelope again. It does not check the
signature or sort owners itself. -/
structure Checked (w : Session) (n : Nat) (x : Part) (o : Observation) : Prop where
  nonempty : o.actualCode.size ≠ 0
  pin : kec o.actualCode.data.toList = kec w.pin.image.data.toList
  split : Split x n
  live : (o.rowAt (row x)).stamp ≠ 0
  approved : Guard.preview w.allow w.cap (o.rowAt (row x)).profile
    (o.rowAt (row x)).root (evidence x) = some true

/-- Model of a successful checkTransaction hook, before execution. -/
structure Hook (w : Session) (bs : Bytes) (caller threshold observed : Nat)
    (xs : List Part) : Prop where
  cap : w.cap ≤ 256
  sender : caller = w.tx.account.safe
  advanced : 0 < observed
  parts : guardParts bs threshold 0 (65*threshold) = some xs
  counted : ∀ x ∈ xs, Checked w (observed-1) x (w.observe x.owner)

/-- No intervening writes. Views.stable proves the read condition from the
hook entry snapshot. Current mode ignores the history word. -/
structure Stable (w : Session) (o : Observation) : Prop where
  binding : kec o.actualCode.data.toList = kec w.pin.image.data.toList → o.actualCode = w.pin.image
  storage : o.seen.getStor o.s.currentTarget = o.after.getStor o.s.currentTarget
  read : ∀ z, z < 2^128 →
    let r := lookupData (words o.s o.seen) z
    (o.rowAt z).profile.val = r.id ∧ (o.rowAt z).stamp.val = r.stamp ∧
      (o.rowAt z).root.val = words o.s o.seen (mapSlot z 7)

end Blanc.Lift.FlatSafeOwner.Bundle
