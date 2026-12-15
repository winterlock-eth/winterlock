import FlatV.MigrationExit
import OwnerEvm.FwdCall

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {S : List B256} {G V : Nat}
    {t ii is oi os : B256} {input out : Bytes} {image : ByteArray}

/-- The adapters use GAS, so the child receives the EIP-150 allowance.
The bound covers a cold dependency and retains the actual access charge. -/
theorem verifier_child (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0)
    (room : S.length < 1024) (gas : 200000 ≤ G) (bound : G < 2^256) (cost : V ≤ 100000)
    (aligned : M.size % 32 = 0) (inside : ii.toNat + is.toNat ≤ M.size)
    (outside : oi.toNat + os.toNat ≤ M.size)
    (wire : (M.read ii.toNat is.toNat).1 = input)
    (code : b.state.getCode t.toAdr = image) (size : image.size ≠ 23)
    (ordinary : s.benvStat.rules.isPrecomp t.toAdr = false)
    (run : Runs s image input out V) :
    ∃ d, Ninst.RunCompiled s (St b (Nat.toB256 G :: t :: ii :: is :: oi :: os :: S) M G)
      (.exec .staticcall) d ∧ StaticCallPost b d S M ii is oi os 1 out ∧
      d.error = b.error ∧ d.gasLeft = G - accessCost t.toAdr b.accessedAddresses - V ∧
      97000 ≤ d.gasLeft := by
  have cold : accessCost t.toAdr b.accessedAddresses ≤ 2600 := by
    unfold accessCost
    split <;> decide
  obtain ⟨d,step,post,left,_⟩ := staticcall_code_post (g := Nat.toB256 G) (S := S)
    (t := t) (ii := ii) (is := is) (oi := oi) (os := os) (G := G) (b := b)
    fork depth room (by rw [toNat_toB256',Nat.mod_eq_of_lt bound]) rfl aligned inside outside
    (by rw [code]; unfold getDelegatedCodeAddress; rw [ite_eq_right (fun h => size h.1)])
    ordinary (by rw [wire,code]; exact run) (by unfold except64th; omega) (by omega)
  refine ⟨d,step,post,?_,left,by omega⟩
  obtain ⟨xl,hf,hr⟩ := step
  exact (Migration.sameStep (n := .exec .staticcall) fork rfl ⟨xl,hf,0,hr 0⟩).1.symm

end Blanc.Lift.FlatSafeOwner.Live
