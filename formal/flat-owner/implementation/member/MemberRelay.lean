import FlatV.MemberExit
import FlatV.MigrationProxy

/-! One relay for every method of the member. A call to the member runs the 45-byte proxy,
which copies the calldata, DELEGATECALLs the implementation and returns or reverts with the
child's bytes (`FlatProxy.forward`, `Lift.member_run`). `delegated` names the child frame
(`MemberCall.inner`, `MemberCall.start`): the implementation's code and the member's calldata,
caller, value, address, static flag, block, transaction context and world state, one call level
less and the forwarded gas. `relay` turns any successful implementation run in that frame into
the member's unique successful run with the same output and world state and no error
(`exit_error` gives the child's clean exit). `memberGas` states the proxy's gas overhead. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Member
open Jaune Blanc Blanc.Lift OwnerEvm FlatProxy Migration MemberCall
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {x : MemberCall} {raw : Devm}

/-- The frame the proxy's DELEGATECALL enters: the implementation's code, the member's
calldata, caller, value, address, static flag, block and transaction context and world state,
one call level less, the forwarded gas, fresh stack and memory and no error. -/
theorem delegated (x : MemberCall) :
    x.inner.code = code ∧ x.inner.data = x.s.data ∧ x.inner.caller = x.s.caller ∧
      x.inner.value = x.s.value ∧ x.inner.currentTarget = x.s.currentTarget ∧
      x.inner.isStatic = x.s.isStatic ∧ x.inner.benvStat = x.s.benvStat ∧
      x.inner.tenvStat = x.s.tenvStat ∧ x.inner.depth = x.s.depth - 1 ∧ x.start.state = x.b.state ∧
      x.start.gasLeft = stipend x.b x.gas ∧ Exec.FreshEntry x.inner x.start ∧ x.start.error = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- Gas at the member's entry for a method whose implementation run needs `fuel` and
returns `n` bytes: the proxy's prefix with the calldata copy (`beforeCost`), warm or cold
access to the implementation, the implementation's `fuel` and the EIP-150 withholding
(`fuel / 63`), and 64 times the proxy's suffix (copying the `n` bytes back and returning),
which the proxy pays from the 1/64 it keeps. -/
def memberGas (s : Sevm) (b : Devm) (fuel n : Nat) : Nat :=
  beforeCost s + access b + fuel + fuel / 63 + 64 * (30 + copyCost (inputMem s) n)

/-- `memberGas` pays for the access, forwards at least `fuel` and leaves the proxy enough
for its suffix. -/
theorem memberGas_funds {fuel n : Nat} (ok : x.Ready) (gas : memberGas x.s x.b fuel n ≤ x.b.gasLeft) :
    access x.b ≤ x.gas ∧ fuel ≤ x.start.gasLeft ∧ x.start.gasLeft < 2^256 ∧
      30 + copyCost (inputMem x.s) n ≤ (x.gas - access x.b) / 64 := by
  have g := ok.gasLeft
  have w := ok.word
  unfold memberGas at gas
  refine ⟨by omega, ?_, ?_, by omega⟩
  · change fuel ≤ stipend x.b x.gas
    unfold stipend except64th
    omega
  · change stipend x.b x.gas < 2^256
    unfold stipend except64th
    omega

/-- A 32-byte word answer. -/
theorem word_length (v : Nat) : (toU8 (be 32 v)).length = 32 := by
  rw [toU8_length, be_length]

/-- One relay for every method: a successful implementation run in the delegated frame
whose output fits a word and whose copy the proxy's kept gas pays is the member's unique
successful run, with the same output and world state, the child's logs appended and no error
(`FlatProxy.forward`, as `Lift.member_run` applies it). -/
theorem relay (ok : x.Ready) (fork : CoveredFork x.s.benvStat.fork)
    (bound : x.s.data.length < 2^256) (paid : access x.b ≤ x.gas)
    (run : Exec 0 x.inner x.start (.ok raw)) (size : raw.output.length < 2^256)
    (after : 30 + copyCost (inputMem x.s) raw.output.length ≤ (x.gas - access x.b) / 64) :
    ∃ post, Nonempty (Exec 0 x.s x.b (.ok post)) ∧ post.output = raw.output ∧
      post.state = raw.state ∧ post.error = none ∧ post.logs = x.b.logs ++ raw.logs ∧
      ∀ out, Exec 0 x.s x.b out → out = .ok post := by
  have clean : raw.error = none := exit_error (s := x.inner) (b := x.start) rfl fork run
  have keep : (x.gas - access x.b) / 64 ≤ (parent x.s x.b x.gas).gasLeft := by
    change _ ≤ x.gas - (stipend x.b x.gas + access x.b)
    unfold stipend except64th
    omega
  have budget : afterCost (inputMem x.s) raw.output true ≤ (parent x.s x.b x.gas).gasLeft + raw.gasLeft := by
    show 29 + copyCost (inputMem x.s) raw.output.length + 1 ≤ _
    omega
  obtain ⟨post, exec, out, state, err, logs⟩ := forward (body := body) (ok := true) (raw := raw)
    ok.image ok.target fork ok.depth ok.fresh bound ok.word ok.gasLeft paid ⟨run⟩ (fun _ => clean) size budget
  have exec' : Nonempty (Exec 0 x.s x.b (.ok post)) := exec
  exact ⟨post, exec', out, state, err, logs, fun _ e => Exec.result_unique e exec'.some⟩

end Blanc.Lift.FlatSafeOwner.Live.Member
