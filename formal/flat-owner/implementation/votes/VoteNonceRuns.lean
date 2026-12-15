import FlatV.LiveStaticFrame

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- At the state of this call, the account replies within the gas bound.
Cold and warm reads may have different costs. -/
def RunsAt (s : Sevm) (state : Jaune.State) (addr : Adr) (input out : Bytes) (V : Nat) : Prop :=
  ∀ msg : Msg, StaticFrame s (state.getCode addr) addr input msg → msg.benv.state = state →
    V ≤ msg.gas → ∃ post, Nonempty (Exec 0 (initSevm msg) (initDevm msg) (.ok post)) ∧
      post.error = none ∧ post.output = out ∧ msg.gas ≤ post.gasLeft + V

variable {sevm : Sevm} {b : Devm} {S : List B256} {M : Mem}

/-- The gas-forwarding calculation of OwnerEvm.staticcall_code_post
with the child execution specialized to the caller's current state. -/
theorem staticcallAt {g t ii is oi os : B256} {G n V : Nat} {out : Bytes}
    (hfork : CoveredFork sevm.benvStat.fork) (hdepth : sevm.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = G) (hn : M.size = n) (h32 : n % 32 = 0) (hin : ii.toNat + is.toNat ≤ n)
    (hout : oi.toNat + os.toNat ≤ n)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : sevm.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : RunsAt sevm b.state t.toAdr (M.read ii.toNat is.toNat).1 out V)
    (hV : V ≤ except64th (G - accessCost t.toAdr b.accessedAddresses))
    (hacc : accessCost t.toAdr b.accessedAddresses ≤ G) :
    ∃ d, Ninst.RunCompiled sevm (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d ∧
      StaticCallPost b d S M ii is oi os 1 out ∧ G ≤ d.gasLeft + accessCost t.toAdr b.accessedAddresses + V ∧
      ∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a := by
  let D := St b (g :: t :: ii :: is :: oi :: os :: S) M G
  let acc := accessCost t.toAdr b.accessedAddresses
  let mcs := except64th (G - acc)
  let d0 := addAccessedAddress (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩) t.toAdr
  have hsplit : calculateMsgCallGas 0 g.toNat d0.gasLeft 0 acc = ⟨mcs + acc, mcs⟩ := by
    have h64 : except64th (G - acc) ≤ G - acc := Nat.sub_le _ _
    show calculateMsgCallGas 0 g.toNat G 0 acc = _
    unfold calculateMsgCallGas
    rw [hg, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.sub_zero, Nat.min_eq_right (by omega)]
    rfl
  have hext : (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩).extCost
      [⟨ii.toNat, is.toNat⟩, ⟨oi.toNat, os.toNat⟩] = 0 := by
    simp only [Devm.extCost, Devm.memory_setMach]
    show calculateMemoryGasCost (memExtsSize M.size _) - calculateMemoryGasCost M.size = 0
    rw [hn, memExtsSize_two h32 hin hout, Nat.sub_self]
  obtain ⟨cpost, hex, herr, hcout, hcgas⟩ := hrun
    (staticMsg sevm d0 (mcs + acc) 0 mcs t ii is oi os t.toAdr (d0.state.getCode t.toAdr) false) (by constructor <;> rfl) rfl
    (by show V ≤ mcs; exact hV)
  have hstep := staticcall_child (sevm := sevm) (devm := D) (hfork.callEra false) rfl hext
    (accessDelegation_plain hplain) (by show acc + 0 = acc; rfl) hsplit
    (by show mcs + acc + 0 ≤ G; have : except64th (G - acc) ≤ G - acc := Nat.sub_le _ _; omega)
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
  · change G ≤ (G - (mcs + acc + 0)) + cpost.gasLeft + acc + V
    have le : mcs ≤ G - acc := Nat.sub_le _ _
    change mcs ≤ cpost.gasLeft + V at hcgas
    omega
  · obtain ⟨xl, hf, hr⟩ := hstep
    exact staticcall_code ⟨xl, hf, 0, hr 0⟩

end Blanc.Lift.FlatSafeOwner.Live.Vote
