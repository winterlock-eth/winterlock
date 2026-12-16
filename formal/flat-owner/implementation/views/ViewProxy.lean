import FlatV.Forward
import OwnerEvm.Callee
import Blanc.ExecDeterminism

namespace FlatProxy
open Jaune Blanc Blanc.Lift OwnerEvm
open OwnerEvm.Proxy (Runs writtenAligned)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {s : Sevm} {b post : Devm} {body : Body} {g : Nat} {key : B256}

/-- The size and gas premises for the proxy suffix apply on either
settled branch. They make no assumption on whether the child succeeds. -/
def Relay (body : Body) (s : Sevm) (b : Devm) (g : Nat) :=
  let c := childAt body s b g (grant b g)
  ∀ d, (Frame.ofCall c).settle (exec (initEvm c)) = .ok d →
    d.output.length < 2^256 ∧
    afterCost (inputMem s) d.output (!d.error.isSome) ≤ (parentAt s b g (grant b g)).gasLeft + d.gasLeft

private theorem resumed (p d : Devm) (stack : p.stack = [0]) :
    ∃ r, Resume.run (.call p 0 0) (.ok d) =
      .ok (St r [flag (!d.error.isSome),0] p.memory (p.gasLeft + d.gasLeft)) ∧
      r.returnData = d.output := by
  have room : p.stack.length < 1024 := by rw [stack]; decide
  cases h : d.error.isSome
  · refine ⟨incorporateChildOnSuccess p d d.output,?_,rfl⟩
    rw [Resume.run_call_ok h room,stack]
    rfl
  refine ⟨incorporateChildOnError p d d.output,?_,rfl⟩
  rw [Resume.run_call_err h room,stack]
  rfl

private theorem suffix {d : Devm}
    (image : s.code = runtime key) (size : d.output.length < 2^256)
    (budget : afterCost (inputMem s) d.output (!d.error.isSome) ≤ (parentAt s b g (grant b g)).gasLeft + d.gasLeft) :
    ∃ r t, Resume.run (.call (parentAt s b g (grant b g)) 0 0) (.ok d) = .ok r ∧
      Runs 32 s r (result (!d.error.isSome) t) ∧ t.output = d.output := by
  obtain ⟨r,resume,ret⟩ := resumed (parentAt s b g (grant b g)) d rfl
  let left := (parentAt s b g (grant b g)).gasLeft + d.gasLeft - afterCost (inputMem s) d.output (!d.error.isSome)
  have tail := afterCall (s := s) (b := r) (m := inputMem s) (g := left)
    (ok := !d.error.isSome) image (writtenAligned (by decide : Mem.empty.size % 32 = 0) s.data)
    (by rw [ret]; exact size)
  rw [ret,show left + _ = _ from Nat.sub_add_cancel budget] at tail
  refine ⟨_,(St r [] ((inputMem s).write 0 d.output) left).withOutput d.output,resume,?_,rfl⟩
  rw [parentAt_mem]
  exact tail

/-- Converse of forwarding. A successful proxy execution forces a
successful delegated execution and preserves its complete return buffer.
The prefix and suffix are the same checked bytecode paths as in forward. -/
theorem delegated (image : s.code = runtime key)
    (target : b.state.getCode implementation.toAdr = body.val)
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (fresh : Exec.FreshEntry s b) (empty : b.returnData = [])
    (bound : s.data.length < 2^256)
    (gas : b.gasLeft = g + beforeCost s) (paid : access b ≤ g)
    (room : Relay body s b g) (run : Exec 0 s b (.ok post)) :
    ∃ raw, Runs 0 (initSevm (childAt body s b g (grant b g))) (initDevm (childAt body s b g (grant b g))) (.ok raw) ∧
      raw.output = post.output := by
  have unique : ∀ {out}, Runs 31 s (callPre s b g) out → out = .ok post := by
    intro out tail
    have start := before image empty bound tail
    have entry := St.self fresh.1 fresh.2
    rw [gas] at entry
    rw [← entry] at start
    exact Exec.result_unique start.some run
  let c := childAt body s b g (grant b g)
  have step := spawnAt image target fork depth bound paid
  have enter : (Frame.ofCall c).enter = .run (initEvm c) :=
    Frame.enter_run_of_nonprecompile (f := Frame.ofCall c) (adr := implementation.toAdr)
      (benv := c.benv) rfl rfl (not_precompile fork)
  have actual := (exec_iff_exec_eq (initEvm c).pc (initEvm c).sta (initEvm c).dyna
    (exec (initEvm c))).mpr rfl
  cases settled : (Frame.ofCall c).settle (exec (initEvm c)) with
  | error e =>
    obtain ⟨e,st,ca,tra⟩ := e
    have fatal := congrArg (Resume.run (.call (parentAt s b g (grant b g)) 0 0)) settled
    rw [Resume.run_call_fatal] at fatal
    cases unique ⟨.runErr step enter actual.some fatal⟩
  | ok d =>
    obtain ⟨size,budget⟩ := room d settled
    obtain ⟨r,t,resume,tail,output⟩ := suffix image size budget
    have eq := unique ⟨.runOk step enter actual.some
      ((congrArg (Resume.run (.call (parentAt s b g (grant b g)) 0 0)) settled).trans resume) tail.some⟩
    cases h : d.error.isSome
    · simp only [result,h,Bool.not_false,ite_true,Except.ok.injEq] at eq
      obtain ⟨raw,hraw,ret⟩ := raw_success settled.symm h
      rw [hraw] at actual
      exact ⟨raw,actual,ret.trans (output.symm.trans (congrArg Devm.output eq))⟩
    simp [result,h] at eq

end FlatProxy

#print axioms FlatProxy.delegated
