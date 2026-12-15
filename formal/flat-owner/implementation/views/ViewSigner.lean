import FlatV.ViewCall

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {q : Call} {w : Bundle.Session} {x : Bundle.Part} {initial : Devm}
    {bs : Bytes} {xs : List Bundle.Part} {caller : Nat}

def Scanned (w : Bundle.Session) (initial : Devm) (bs : Bytes) (caller : Nat)
    (xs : List Bundle.Part) :=
  Bundle.Parsed bs caller w.tx.account.safe w.threshold w.tx.nonce (kec w.pin.image.data.toList)
    xs (Bundle.Verified initial w.allow w.cap (rows initial))

/-- The signer observation is constructed from the successful call. The
session supplies only the codec, state model and authority environment. -/
structure Observed (w : Bundle.Session) (initial : Devm) (x : Bundle.Part) (q : Call)
    (o : Bundle.Observation) : Prop where
  called : Bundle.Called w x o
  same : Bundle.Stable w o
  image : o.actualCode = initial.getCode (Nat.toB256 x.owner).toAdr
  present : (initial.getCode (Nat.toB256 x.owner).toAdr).toList ≠ []
  lookup : o.rowAt = rows initial x.owner
  frame : ∃ m, Entry q m ∧ o.s = initSevm m ∧ o.before = initDevm m ∧ o.after.output = q.output
  result : q.output = Sign.magic o.s
  codec : o.codec = (w.observe x.owner).codec
  model : o.model = (w.observe x.owner).model
  env : o.env = (w.observe x.owner).env

private theorem abi {m : Msg} (data : m.data = q.input) (c : CheckedCall w initial x q) :
    x.envelope = (initSevm m).data.sliceD (Sign.pos (initSevm m)) (Sign.size (initSevm m)) 0 ∧
    Bundle.dispatched w.version (initSevm m) (w.digest w.tx) := by
  have input := c.input
  cases h : w.version <;>
    simp only [h,Bundle.dispatched,Sign.pos,Sign.size,Edit.slicePtr,Edit.sliceWord,Edit.sliceLen,
      cdw,initSevm,data] at input ⊢ <;> exact input

theorem observed (scan : Scanned w initial bs caller xs) (hx : x ∈ xs)
    (c : CheckedCall w initial x q) : ∃ o, Observed w initial x q o := by
  have addr : (Nat.toB256 x.owner).toAdr = q.target := by rw [← c.target,toB256_toNat,toAdr_toB256]
  obtain ⟨_,u,seen,_,hash⟩ := scan.checked x hx
  rw [addr,seen.unchanged.code _ c.present] at hash
  have image := c.binding hash
  obtain ⟨m,d,h,⟨run⟩,out⟩ :=
    implementationCall c.fork c.regular (c.codeAt.trans image) c.member c.response
  have target : ownerOf (initSevm m) = x.owner := by
    change m.currentTarget.toB256.toNat = _
    rw [h.target,c.target]
  have wallet : Sign.wallet (initSevm m) = w.tx.account := by
    change (⟨m.benv.stat.chainId.toB256.toNat,m.caller.toB256.toNat⟩ : Flat.Account) = _
    rw [h.stat,h.sender]
    exact c.account
  have fork : CoveredFork (initSevm m).benvStat.fork := by
    change CoveredFork m.benv.stat.fork
    rw [h.stat]; exact c.fork
  obtain ⟨input,selector⟩ := abi h.input c
  have ctx := c.context m h
  obtain ⟨_,storage,magic,_⟩ :=
    Sign.signed_bridge (s:=initSevm m) (b:=initDevm m) h.image ⟨rfl,rfl⟩ fork
      (Bundle.dispatch selector).1 run ctx
  let o : Bundle.Observation := {w.observe x.owner with
    s := initSevm m, before := initDevm m, after := d, seen := initial,
    actualCode := initial.getCode q.target, rowAt := rows initial x.owner}
  refine ⟨o,⟨target,wallet,input,selector,fun _ => ⟨h.image,fork,⟨rfl,rfl⟩,⟨run⟩,ctx⟩⟩,
    stable (fun _ => image) ?_ ?_,by rw [addr],by rw [addr]; exact c.present,rfl,
    ⟨m,h,rfl,rfl,out⟩,out.symm.trans magic,rfl,rfl,rfl⟩
  · change initial.getStor m.currentTarget = d.getStor m.currentTarget
    rw [storage,h.target,(Bundle.StableFrame.of_state h.state).stor]
    exact c.storage
  change rows initial x.owner = rows initial (ownerOf (initSevm m))
  rw [target]

end Blanc.Lift.FlatSafeOwner.Views
