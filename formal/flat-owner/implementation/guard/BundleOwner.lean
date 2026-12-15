import FlatV.BundleFacts
import FlatV.GuardReference

namespace Blanc.Lift.FlatSafeOwner.Bundle
open Jaune Blanc Blanc.Lift OwnerEvm Flat Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {w : Session} {o : Observation} {x : Part} {k : Credential}

def domain (w : Session) (x : Part) : Agile.Domain := ⟨x.owner,w.tx.account.chain⟩

def approval (o : Observation) := Sign.request o.s o.model (group o)

def report (w : Session) (x : Part) (o : Observation) :=
  External.inspect o.env (domain w x) (External.erase o.model) (demand w w.tx) (approval o)

structure Counted (w : Session) (x : Part) (o : Observation) : Prop where
  runtime : o.actualCode = w.pin.image
  signer : ownerOf o.s = x.owner
  account : Sign.wallet o.s = w.tx.account
  digest : Sign.asked o.s = w.digest w.tx
  magic : o.after.output = Sign.magic o.s
  input : x.envelope = o.s.data.sliceD (Sign.pos o.s) (Sign.size o.s) 0
  rowId : row x = Sign.row o.s
  kind : lane x = Sign.kind o.s
  transaction : Sign.kind o.s ≠ 2
  nonceUsed : Sign.nonce o.s = w.tx.nonce
  sameProof : proof x = Sign.signature o.s
  suffix : x.envelope.drop 416 = Sign.signature o.s ++ evidence x
  nonzero : (o.rowAt (row x)).stamp ≠ 0
  stamp : (o.rowAt (row x)).stamp.val = o.codec.stamp o.model.ledger (Sign.signer o.s) (group o)
  root : (o.rowAt (row x)).root.val = words o.s o.before (mapSlot (row x) 7)
  active : ∃ k, Agile.row o.model (Sign.signer o.s) = some (k,group o)
  valid : Agile.base o.env (domain w x) o.model (demand w w.tx) (approval o) = true
  inspected : ∃ r, report w x o = some r ∧ r.use = .transaction ∧
    (o.rowAt (row x)).profile.val = Agile.ident r.profile
  approved : Guard.preview w.allow w.cap (o.rowAt (row x)).profile
    (o.rowAt (row x)).root (evidence x) = some true

private theorem agrees (stable : Stable w o) (readable : row x < 2^128)
    (same : row x = Sign.row o.s)
    (stor : o.after.getStor = o.before.getStor)
    (ctx : Sign.Context o.s o.before o.codec o.model o.env)
    (found : Agile.row o.model (Sign.signer o.s) = some (k,group o)) :
    (o.rowAt (row x)).profile.val = Agile.ident (Policy.scheme k.key) ∧
    (o.rowAt (row x)).stamp.val = o.codec.stamp o.model.ledger (Sign.signer o.s) (group o) ∧
    (o.rowAt (row x)).root.val = words o.s o.before (mapSlot (row x) 7) := by
  have inherited : words o.s o.seen = words o.s o.before := by
    funext j
    change ((o.seen.getStor o.s.currentTarget).get (Nat.toB256 j)).toNat =
      ((o.before.getStor o.s.currentTarget).get (Nat.toB256 j)).toNat
    rw [stable.storage,stor]
  have live := stable.read _ readable
  dsimp only at live
  rw [inherited] at live
  rw [same] at live ⊢
  obtain ⟨_,rep⟩ := ctx.row
  have corr := row_corresponds (s:=o.s) (b:=o.before) ctx.hash (Sign.rowId_signer o.s) rfl
  simp only [rep.credential,found,Option.map_some] at corr
  exact ⟨live.1.trans corr.1,live.2.1.trans corr.2.2.1,live.2.2⟩

theorem counted (called : Called w x o) (stable : Stable w o)
    (checked : Checked w w.tx.nonce x o) : Counted w x o := by
  have runtime := stable.binding checked.pin
  obtain ⟨image,fork,fresh,⟨run⟩,ctx⟩ := called.run runtime
  obtain ⟨sel,digest⟩ := dispatch called.selector
  obtain ⟨env,stor,magic,k,g,found,_,valid⟩ := Sign.signed_bridge image fresh fork sel run ctx
  obtain ⟨same,laneEq,tx,n,proofEq,tail⟩ := split_agrees env called.input checked.split
  have gEq : group o = g := by rw [group,found]; rfl
  rw [← gEq] at found valid
  have account := called.caller
  have domainEq : FlatSafeOwner.domain o.s = domain w x := by
    have chain : chainOf o.s = w.tx.account.chain := congrArg Account.chain account
    rw [FlatSafeOwner.domain,domain,called.target,chain]
  have demandEq : Sign.demand o.s = demand w w.tx := by
    simp only [Sign.demand,account,Sign.purpose,ite_eq_right tx,Agile.nonceOf,n,digest,demand]
  rw [domainEq,demandEq] at valid
  obtain ⟨profile,stamp,root⟩ := agrees stable checked.split.addressable same stor ctx found
  refine ⟨runtime,called.target,account,digest,magic,called.input,same,laneEq,tx,n,proofEq,tail,
    checked.live,stamp,root,
    ⟨k,found⟩,valid,?_,checked.approved⟩
  have yes : Agile.base o.env (domain w x) (External.shell (External.erase o.model))
      (demand w w.tx) (approval o) = true := valid
  have live : (((External.erase o.model).current.book (approval o).group).get (approval o).q.id) =
      some (k,group o) := found
  rw [report,External.inspect,ite_eq_left yes,live,Option.map_some]
  refine ⟨_,rfl,?_,profile⟩
  simp only [approval,Sign.request,Sign.query,Sign.purpose,ite_eq_right tx,Policy.purpose]

end Blanc.Lift.FlatSafeOwner.Bundle
