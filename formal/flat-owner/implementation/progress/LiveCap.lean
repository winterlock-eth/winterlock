import FlatV.LiveStaticFrame

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {sevm : Sevm} {b : Devm} {S : List B256} {M : Mem}

/-- The verifier answers on the exact bytes with the gas actually forwarded.
No assumption on its remaining gas or on a variable cost function. -/
def Answers (s : Sevm) (state : Jaune.State) (addr : Adr) (input out : Bytes) : Prop :=
  ∀ msg : Msg, StaticFrame s (state.getCode addr) addr input msg →
    (∀ a, (state.getCode a).toList ≠ [] → msg.benv.state.getCode a = state.getCode a) →
    msg.gas = 3000000 →
    ∃ cpost, Nonempty (Exec 0 (initSevm msg) (initDevm msg) (.ok cpost)) ∧
      cpost.error = none ∧ cpost.output = out

/-- Like OwnerEvm.staticcall_code_post, but with a fixed stipend. The
budget covers cold access and a child that uses the entire stipend. -/
theorem call_capped {g t ii is oi os : B256} {G n : Nat} {out : Bytes}
    (hfork : CoveredFork sevm.benvStat.fork) (hdepth : sevm.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = 3000000) (hn : M.size = n) (h32 : n % 32 = 0) (hin : ii.toNat + is.toNat ≤ n)
    (hout : oi.toNat + os.toNat ≤ n)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : sevm.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : Answers sevm b.state t.toAdr (M.read ii.toNat is.toNat).1 out)
    (gas : 3100000 ≤ G) :
    ∃ d, Ninst.RunCompiled sevm (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d ∧
      StaticCallPost b d S M ii is oi os 1 out ∧ G ≤ d.gasLeft + 3002600 ∧
      ∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a := by
  let D := St b (g :: t :: ii :: is :: oi :: os :: S) M G
  let acc := accessCost t.toAdr b.accessedAddresses
  let mcs := 3000000
  have limit : acc ≤ 2600 := by
    unfold acc accessCost
    split <;> decide
  have hacc : acc ≤ G := by omega
  let d0 := addAccessedAddress (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩) t.toAdr
  have hsplit : calculateMsgCallGas 0 g.toNat d0.gasLeft 0 acc = ⟨mcs + acc, mcs⟩ := by
    have h64 : 3000000 ≤ except64th (G - acc) := by unfold except64th; omega
    show calculateMsgCallGas 0 g.toNat G 0 acc = _
    unfold calculateMsgCallGas
    rw [hg, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.sub_zero, Nat.min_eq_left h64]
    rfl
  have hext : (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩).extCost
      [⟨ii.toNat, is.toNat⟩, ⟨oi.toNat, os.toNat⟩] = 0 := by
    simp only [Devm.extCost, Devm.memory_setMach]
    show calculateMemoryGasCost (memExtsSize M.size _) - calculateMemoryGasCost M.size = 0
    rw [hn, memExtsSize_two h32 hin hout, Nat.sub_self]
  obtain ⟨cpost, hex, herr, hcout⟩ := hrun
    (staticMsg sevm d0 (mcs + acc) 0 mcs t ii is oi os t.toAdr (d0.state.getCode t.toAdr) false)
    (by constructor <;> rfl) (fun _ _ => rfl) rfl
  have hstep := staticcall_child (sevm := sevm) (devm := D) (hfork.callEra false) rfl hext
    (accessDelegation_plain hplain) (by show acc + 0 = acc; rfl) hsplit
    (by show mcs + acc + 0 ≤ G; unfold mcs; omega)
    hdepth hpre hroom hex herr
  refine ⟨_, hstep, ?_, ?_, ?_⟩
  · obtain ⟨xl, hf, hr⟩ := hstep
    obtain ⟨flag, out', hpost, -⟩ := ri_staticcall hfork ⟨xl, hf, 0, hr 0⟩
    have h1 : flag = 1 := by
      have : (1 : B256) :: S = flag :: S := hpost.stack
      exact (List.cons.inj this).1.symm
    have h2 : out' = out := by
      have : cpost.output = out' := hpost.returnData
      rw [← this, hcout]
    subst h1 h2
    exact hpost
  · show G ≤ (G - (mcs + acc + 0)) + cpost.gasLeft + 3002600
    unfold mcs
    omega
  · obtain ⟨xl, hf, hr⟩ := hstep
    exact staticcall_code ⟨xl, hf, 0, hr 0⟩

end Blanc.Lift.FlatSafeOwner.Live
