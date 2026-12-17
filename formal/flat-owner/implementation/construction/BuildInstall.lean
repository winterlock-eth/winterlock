import FlatV.BuildFront
import FlatV.BuildDecode
import FlatV.BuildCheck
import FlatV.InstallExact

/-! # Construction succeeds within a bound

`build_raw`: from the creation frame's entry, the constructor halts having
spent at most 41,887 gas. `build_install`: with 57,287 gas (that bound plus
the 15,400 code deposit of the 77-byte runtime) `processCreateMessage`
installs the member. The premises are the four facts `Installed` reports
(the implementation's and the verifier's code hashes, a nonzero key, a
nonzero genesis stamp); no execution is a premise. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (mword extHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- What the successful branch checks, stated on the creation frame. -/
structure Ready (s : Sevm) (b : Devm) (pk : Nat) : Prop where
  implementation : extHash b FlatProxy.implementation.toAdr = Nat.toB256 runtimeHash
  verifier : extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash
  material : Nat.toB256 pk ≠ 0
  root : stampWord s pk ≠ 0

variable {s : Sevm} {b : Devm} {pk G : Nat}

theorem build_raw (image : s.code = creation (args pk)) (fork : CoveredFork s.benvStat.fork)
    (write : s.isStatic = false) (zero : s.value = 0) (valid : Ready s b pk) (gas : 41887 ≤ G) :
    ∃ raw, SFunc.RunExact prog s (St b [] Mem.empty G) t_0000_c0 (.halted raw) ∧
      G - raw.gasLeft ≤ 41887 := by
  have dec := build_decode (G := G - 41887 + 41641) (b := b) (tag := Nat.toB256 46) (S := []) fork
    (abi pk) (buf_size pk) (by decide +kernel) (by simp)
  have abi' := abi pk
  obtain ⟨_,⟨raw,rfl,paid⟩,run⟩ := build_check (G := G - 41887) fork (constant image) write (buf_size pk)
    abi'.wf abi'.free valid.implementation valid.verifier valid.material valid.root
  refine ⟨raw,?_,by omega⟩
  rw [show G = G - 41887 + 41641 + 128 + 118 by omega]
  exact build_front image fork zero dec run

/-- Launch at PC zero of the creation frame. The budget includes the
77-byte code deposit (15,400 gas). Transaction and CREATE overhead are
outside it. -/
theorem build_install {msg : Msg} (image : msg.code = creation (args pk)) (create : msg.codeAddress = none)
    (fork : CoveredFork msg.benv.stat.fork) (write : msg.isStatic = false) (zero : msg.value = 0)
    (valid : Ready (frame msg) (entry msg) pk) (gas : 57287 ≤ msg.gas) :
    ∃ post, processCreateMessage msg = .ok post ∧ Installed msg post pk ∧
      msg.gas - 57287 ≤ post.gasLeft := by
  obtain ⟨raw,run,paid⟩ := build_raw (G := msg.gas) image fork write zero valid (by omega)
  have exactRun : SProg.RunExact prog (frame msg) (entry msg) raw := ⟨t_0000_c0,rfl,run⟩
  obtain ⟨post,h,ok,_,left⟩ := installs_exact (cost := 41887) image create fork zero gas exactRun paid
  exact ⟨post,h,ok,left⟩

end Blanc.Lift.Init.Member
