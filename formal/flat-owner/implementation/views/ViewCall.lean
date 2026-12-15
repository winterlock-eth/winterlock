import FlatV.ViewMember
import FlatV.BundleFinish

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm FlatProxy
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Identify the observation with this snapshot. Only the image binding
and storage comparison between signature validation and the hook remain. -/
theorem stable {w : Bundle.Session} {o : Bundle.Observation}
    (binding : kec o.actualCode.data.toList = kec w.pin.image.data.toList → o.actualCode = w.pin.image)
    (storage : o.seen.getStor o.s.currentTarget = o.after.getStor o.s.currentTarget)
    (lookup : o.rowAt = rows o.seen (ownerOf o.s)) : Bundle.Stable w o := by
  refine ⟨binding,storage,?_⟩
  intro z _
  rw [lookup]
  simp only [rows,← owner_eq,toAdr_toB256,words,and_self]

/-- The Safe's STATICCALL before interpreting the target's code. -/
structure Call where
  safe : Sevm
  before : Devm
  target : Adr
  input : Bytes
  output : Bytes

/-- Facts passed from the caller to the actual implementation frame.
Both the direct call and the member's delegated child preserve these. -/
structure Entry (q : Call) (m : Msg) : Prop where
  image : m.code = code
  input : m.data = q.input
  stat : m.benv.stat = q.safe.benvStat
  state : (initDevm m).state = q.before.state
  zero : m.value = 0
  static : m.isStatic = true
  target : m.currentTarget = q.target
  sender : m.caller = q.safe.currentTarget

structure Forwarding (q : Call) : Prop where
  depth : 1 < q.safe.depth
  installed : q.before.getCode implementation.toAdr = code
  size : q.input.length < 2^256
  resources : ∀ (m : Msg) (d : Devm), m.code = runtime → m.data = q.input →
    m.benv.stat = q.safe.benvStat → (initDevm m).state = q.before.state →
    m.value = 0 → m.isStatic = true → m.currentTarget = q.target →
    m.depth = q.safe.depth - 1 → m.caller = q.safe.currentTarget →
    Exec 0 (initSevm m) (initDevm m) (.ok d) →
    ∃ g, m.gas = g + beforeCost (initSevm m) ∧ access (initDevm m) ≤ g ∧
      Relay body (initSevm m) (initDevm m) g

variable {q : Call} {image : Bundle.Runtime} {w : Bundle.Session} {x : Bundle.Part}
    {initial : Devm}

/-- Extract a successful implementation execution from Safe's successful
call. The delegated child and its return data are consequences. -/
theorem implementationCall (fork : CoveredFork q.safe.benvStat.fork)
    (regular : q.safe.benvStat.rules.isPrecomp q.target = false)
    (pin : q.before.getCode q.target = image.image)
    (member : image = .member → Forwarding q)
    (response : StaticAnswered q.safe q.before q.target q.input q.output) :
    ∃ m d, Entry q m ∧ Nonempty (Exec 0 (initSevm m) (initDevm m) (.ok d)) ∧ d.output = q.output := by
  have size : (q.before.getCode q.target).size ≠ eoaDelegatedCodeLength := by
    rw [pin]
    cases image
    · change code.size ≠ _
      rw [code_size]; decide
    change runtime.size ≠ _
    rw [runtime_len]; decide
  obtain ⟨m,mc,data,stat,state,value,static,target,depth,sender,d,⟨run⟩,ret⟩ :=
    StaticAnswered.runFrom response (plain size) regular
  cases image with
  | direct =>
    exact ⟨m,d,⟨mc.trans pin,data,stat,state,value,static,target,sender⟩,⟨run⟩,ret⟩
  | member =>
    obtain ⟨room,installed,bound,resources⟩ := member rfl
    have present : (initDevm m).state.getCode implementation.toAdr = body.val := by
      rw [state]
      exact installed
    have covered : CoveredFork m.benv.stat.fork := by rw [stat]; exact fork
    obtain ⟨g,gas,paid,relay⟩ := resources m d (mc.trans pin) data stat state value static target depth sender run
    obtain ⟨raw,ok,output⟩ := delegated (body:=body) (s:=initSevm m) (b:=initDevm m)
      (mc.trans pin) present covered (by change m.depth ≠ 0; omega) ⟨rfl,rfl⟩ rfl
      (by change m.data.length < _; rw [data]; exact bound) gas paid relay run
    exact ⟨childAt body (initSevm m) (initDevm m) g (grant (initDevm m) g),raw,
      ⟨rfl,data,stat,state,value,static,target,sender⟩,ok,output.trans ret⟩

/-- The release-specific data and ordering premises are Safe's. No owner
execution, magic value, row answer or approval is assumed. -/
structure CheckedCall (w : Bundle.Session) (initial : Devm) (x : Bundle.Part) (q : Call) : Prop where
  target : q.target.toB256.toNat = x.owner
  account : (⟨chainOf q.safe,ownerOf q.safe⟩ : Flat.Account) = w.tx.account
  input : let s := {q.safe with data := q.input}
          x.envelope = q.input.sliceD (Sign.pos s) (Sign.size s) 0 ∧
          Bundle.dispatched w.version s (w.digest w.tx)
  fork : CoveredFork q.safe.benvStat.fork
  regular : q.safe.benvStat.rules.isPrecomp q.target = false
  response : StaticAnswered q.safe q.before q.target q.input q.output
  codeAt : q.before.getCode q.target = initial.getCode q.target
  present : (initial.getCode q.target).toList ≠ []
  binding : kec (initial.getCode q.target).data.toList = kec w.pin.image.data.toList →
    initial.getCode q.target = w.pin.image
  storage : initial.getStor q.target = q.before.getStor q.target
  member : w.pin = .member → Forwarding q
  context : ∀ m, Entry q m → let o := w.observe x.owner
    Sign.Context (initSevm m) (initDevm m) o.codec o.model o.env

end Blanc.Lift.FlatSafeOwner.Views
