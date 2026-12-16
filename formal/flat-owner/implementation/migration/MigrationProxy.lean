import FlatV.MigrationSequence

namespace Blanc.Lift.FlatSafeOwner.Live.Migration
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatProxy
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- An external member call. The gas parameter is measured just before
the proxy pays for access and forwards the EIP-150 stipend; `key` is the
32-byte key the member's runtime carries after the proxy bytes. -/
structure MemberCall where
  s : Sevm
  b : Devm
  gas : Nat
  key : B256

namespace MemberCall
variable {x y : MemberCall} {raw post : Devm} {sel fuel : Nat}

def inner (x : MemberCall) := initSevm (child body x.s x.b x.gas)
def start (x : MemberCall) := initDevm (child body x.s x.b x.gas)

structure Ready (x : MemberCall) : Prop where
  deployed : x.b.state.getCode x.s.currentTarget = FlatProxy.runtime x.key
  image : x.s.code = FlatProxy.runtime x.key
  target : x.b.state.getCode implementation.toAdr = code
  depth : x.s.depth ≠ 0
  fresh : x.b.stack = [] ∧ x.b.memory = .empty ∧ x.b.returnData = [] ∧ x.b.error = none
  word : x.gas < 2 ^ 256
  gasLeft : x.b.gasLeft = x.gas + beforeCost x.s

/-- Only the shape of an already successful child exit. Existence of
the run and its actual storage changes are established separately. -/
def ReturnsVoid (x : MemberCall) :=
  ∀ d, Exec 0 x.inner x.start (.ok d) → d.error = none ∧ d.output = []

/-- A deterministic run from the first instruction of each image. -/
structure Delivered (x : MemberCall) (raw post : Devm) : Prop where
  childRun : Success x.inner x.start raw
  proxyRun : Success x.s x.b post
  clean : post.error = none
  empty : post.output = []
  state : post.state = raw.state

/-- Even if the child uses its entire stipend, a call funded for either
migration method reserves enough gas to copy an empty result and return. -/
theorem reserve (enough : 3700000 ≤ x.start.gasLeft) :
    access x.b ≤ x.gas ∧ afterCost (inputMem x.s) [] true ≤ (parent x.s x.b x.gas).gasLeft := by
  change 3700000 ≤ stipend x.b x.gas at enough
  have cost : afterCost (inputMem x.s) [] true = 33 := by
    simp [afterCost,FlatProxy.copyCost,branchCost,memExtSize,ceilDiv]
  rw [cost]
  change _ ∧ 33 ≤ x.gas - (stipend x.b x.gas + access x.b)
  unfold stipend except64th at *
  omega

theorem deliver (ok : Ready x) (entry : Entry x.inner x.start sel fuel)
    (floor : 3700000 ≤ fuel) (shape : ReturnsVoid x) (done : Success x.inner x.start raw) :
    ∃ post, Delivered x raw post := by
  obtain ⟨paid,left⟩ := reserve (x := x) (floor.trans entry.budget)
  obtain ⟨clean,empty⟩ := shape raw done.1.some
  have bound : x.s.data.length < 2^256 :=
    lt_trans entry.limit (by decide : 2^64 < (2:Nat)^256)
  obtain ⟨_,post,run,out,state,err⟩ := member_run (s := x.s) (raw := raw) ok.image ok.target
    entry.fork ok.depth ok.fresh bound ok.word ok.gasLeft paid done.1 clean
    (by rw [empty]; decide) (by rw [empty]; exact Nat.le_add_right_of_le left)
  exact ⟨post,done,⟨run,fun _ e => Exec.result_unique e run.some⟩,err,out.trans empty,state⟩

theorem enter (x : MemberCall) : Continues x.s x.b x.inner x.start := ⟨rfl,rfl,rfl,rfl⟩

theorem Delivered.exit (h : Delivered x raw post) : Continues x.inner raw x.s post := by
  refine ⟨rfl,rfl,?_,?_⟩
  · have eq : post.getStor = raw.getStor := fromState h.state
    exact congrArg (fun f => fun i => ((f x.s.currentTarget).get (Nat.toB256 i)).toNat) eq
  · unfold selfCode ownerOf
    exact getCode_of_state h.state _

theorem Delivered.next (h : Delivered x raw post) (link : Continues x.s post y.s y.b) :
    Continues x.inner raw y.inner y.start :=
  ⟨link.account,link.chain,link.storage.trans h.exit.storage,link.self.trans h.exit.self⟩

end MemberCall
end Blanc.Lift.FlatSafeOwner.Live.Migration
