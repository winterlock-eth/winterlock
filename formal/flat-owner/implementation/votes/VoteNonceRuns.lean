import FlatV.LiveStaticFrame
import FlatV.LiveSpent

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
      d.gasLeft ≤ G ∧ ∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a := by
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
  have spent : cpost.gasLeft ≤ mcs := by
    obtain ⟨ex⟩ := hex
    have h := Exec.settledGasLe ex none cpost rfl
    change cpost.gasLeft + _ + _ ≤ mcs + 0 + 0 at h
    omega
  have hstep := staticcall_child (sevm := sevm) (devm := D) (hfork.callEra false) rfl hext
    (accessDelegation_plain hplain) (by show acc + 0 = acc; rfl) hsplit
    (by show mcs + acc + 0 ≤ G; have : except64th (G - acc) ≤ G - acc := Nat.sub_le _ _; omega)
    hdepth hpre hroom hex herr
  refine ⟨_, hstep, ?_, ?_, ?_, ?_⟩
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
  · change (G - (mcs + acc + 0)) + cpost.gasLeft ≤ G
    have le : mcs ≤ G - acc := Nat.sub_le _ _
    omega
  · obtain ⟨xl, hf, hr⟩ := hstep
    exact staticcall_code ⟨xl, hf, 0, hr 0⟩

/-- `staticcallAt` when the call grows memory to `n` bytes: the expansion is
paid before the 63/64 split. -/
theorem staticcallGrow {g t ii is oi os : B256} {G n V : Nat} {out : Bytes}
    (hfork : CoveredFork sevm.benvStat.fork) (hdepth : sevm.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = G) (hn : memExtsSize M.size [(ii.toNat, is.toNat), (oi.toNat, os.toNat)] = n)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : sevm.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : RunsAt sevm b.state t.toAdr (M.read ii.toNat is.toNat).1 out V)
    (hV : V ≤ except64th (G - (calculateMemoryGasCost n - calculateMemoryGasCost M.size) -
      accessCost t.toAdr b.accessedAddresses))
    (hacc : (calculateMemoryGasCost n - calculateMemoryGasCost M.size) + accessCost t.toAdr b.accessedAddresses ≤ G) :
    ∃ d, Ninst.RunCompiled sevm (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.exec .staticcall) d ∧
      StaticCallPost b d S M ii is oi os 1 out ∧
      G ≤ d.gasLeft + (calculateMemoryGasCost n - calculateMemoryGasCost M.size) +
        accessCost t.toAdr b.accessedAddresses + V ∧
      d.gasLeft ≤ G ∧ ∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a := by
  let D := St b (g :: t :: ii :: is :: oi :: os :: S) M G
  let acc := accessCost t.toAdr b.accessedAddresses
  let ext := calculateMemoryGasCost n - calculateMemoryGasCost M.size
  let mcs := except64th (G - ext - acc)
  let d0 := addAccessedAddress (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩) t.toAdr
  have hsplit : calculateMsgCallGas 0 g.toNat d0.gasLeft ext acc = ⟨mcs + acc, mcs⟩ := by
    have h64 : except64th (G - ext - acc) ≤ G - ext - acc := Nat.sub_le _ _
    show calculateMsgCallGas 0 g.toNat G ext acc = _
    unfold calculateMsgCallGas
    rw [hg, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.min_eq_right (by omega)]
    rfl
  have hext : (D.setMach ⟨S, D.memory, D.gasLeft, D.stateGas⟩).extCost
      [⟨ii.toNat, is.toNat⟩, ⟨oi.toNat, os.toNat⟩] = ext := by
    simp only [Devm.extCost, Devm.memory_setMach]
    show calculateMemoryGasCost (memExtsSize M.size _) - calculateMemoryGasCost M.size = _
    rw [hn]
  obtain ⟨cpost, hex, herr, hcout, hcgas⟩ := hrun
    (staticMsg sevm d0 (mcs + acc) 0 mcs t ii is oi os t.toAdr (d0.state.getCode t.toAdr) false) (by constructor <;> rfl) rfl
    (by show V ≤ mcs; exact hV)
  have spent : cpost.gasLeft ≤ mcs := by
    obtain ⟨ex⟩ := hex
    have h := Exec.settledGasLe ex none cpost rfl
    change cpost.gasLeft + _ + _ ≤ mcs + 0 + 0 at h
    omega
  have hstep := staticcall_child (sevm := sevm) (devm := D) (hfork.callEra false) rfl hext
    (accessDelegation_plain hplain) (by show acc + 0 = acc; rfl) hsplit
    (by show mcs + acc + ext ≤ G; have : except64th (G - ext - acc) ≤ G - ext - acc := Nat.sub_le _ _; omega)
    hdepth hpre hroom hex herr
  refine ⟨_, hstep, ?_, ?_, ?_, ?_⟩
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
  · change G ≤ (G - (mcs + acc + ext)) + cpost.gasLeft + ext + acc + V
    have le : mcs ≤ G - ext - acc := Nat.sub_le _ _
    change mcs ≤ cpost.gasLeft + V at hcgas
    omega
  · change (G - (mcs + acc + ext)) + cpost.gasLeft ≤ G
    have le : mcs ≤ G - ext - acc := Nat.sub_le _ _
    omega
  · obtain ⟨xl, hf, hr⟩ := hstep
    exact staticcall_code ⟨xl, hf, 0, hr 0⟩

/-- `STATICCALL` with all the gas left (`GAS` right before it), forward: the
callee replies `out` within `V` gas at the current state. -/
theorem Reaches.staticcallAll {fs : List SFunc} {f : SFunc} {P : Outcome → Prop}
    {g t ii is oi os : B256} {G V : Nat} {out : Bytes}
    (hfork : CoveredFork sevm.benvStat.fork) (hdepth : sevm.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = G) (al : M.size % 32 = 0) (hin : ii.toNat + is.toNat ≤ M.size)
    (hout : oi.toNat + os.toNat ≤ M.size)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : sevm.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : RunsAt sevm b.state t.toAdr (M.read ii.toNat is.toNat).1 out V)
    (hV : V + G / 64 + 2600 ≤ G)
    (k : ∀ d : Devm, d.getStor = b.getStor → (∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a) →
      d.returnData = out → G ≤ d.gasLeft + 2600 + V → d.gasLeft ≤ G →
      Forward.Reaches fs sevm (St d (1 :: S)
        ((M.extends [(ii.toNat, is.toNat), (oi.toNat, os.toNat)]).write oi.toNat (out.take os.toNat))
        d.gasLeft) f P) :
    Forward.Reaches fs sevm (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.next (.exec .staticcall) f) P := by
  have acc : accessCost t.toAdr b.accessedAddresses ≤ 2600 := by
    unfold accessCost
    split <;> decide
  obtain ⟨d, step, post, cost, le, code⟩ := staticcallAt (n := M.size) hfork hdepth hroom hg rfl al hin hout
    hplain hpre hrun (by unfold except64th; omega) (by omega)
  refine Forward.Reaches.back (fun _ r => rx_staticcall_at hfork step post r)
    (k d (funext post.stor) code post.returnData (by omega) le)

/-- `staticcallGrow` as a walk step: all the gas left, memory grows to `n`. -/
theorem Reaches.staticcallGrow {fs : List SFunc} {f : SFunc} {P : Outcome → Prop}
    {g t ii is oi os : B256} {G n V i w o z : Nat} {out : Bytes}
    (hfork : CoveredFork sevm.benvStat.fork) (hdepth : sevm.depth ≠ 0) (hroom : S.length < 1024)
    (hg : g.toNat = G) (hii : ii.toNat = i) (his : is.toNat = w) (hoi : oi.toNat = o) (hos : os.toNat = z)
    (hn : memExtsSize M.size [(i, w), (o, z)] = n) (grow : M.size ≤ n)
    (hplain : getDelegatedCodeAddress (b.state.getCode t.toAdr) = none)
    (hpre : sevm.benvStat.rules.isPrecomp t.toAdr = false)
    (hrun : RunsAt sevm b.state t.toAdr (M.read i w).1 out V)
    (hV : V + G / 64 + calculateMemoryGasCost n + 2600 ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ d : Devm, d.getStor = b.getStor → (∀ a, (b.getCode a).toList ≠ [] → d.getCode a = b.getCode a) →
      d.returnData = out →
      G + calculateMemoryGasCost M.size ≤ d.gasLeft + calculateMemoryGasCost n + 2600 + V → d.gasLeft ≤ G →
      Forward.Reaches fs sevm (St d (1 :: S) ((M.extends [(i, w), (o, z)]).write o (out.take z))
        d.gasLeft) f P) :
    Forward.Reaches fs sevm (St b (g :: t :: ii :: is :: oi :: os :: S) M G) (.next (.exec .staticcall) f) P := by
  subst hii his hoi hos
  have acc : accessCost t.toAdr b.accessedAddresses ≤ 2600 := by
    unfold accessCost
    split <;> decide
  have cm := Forward.calc_mono grow
  obtain ⟨d, step, post, cost, le, code⟩ := Vote.staticcallGrow (G := G) (n := n) (V := V) hfork hdepth hroom hg hn
    hplain hpre hrun (by unfold except64th; omega) (by omega)
  exact Forward.Reaches.back (fun _ r => rx_staticcall_at hfork step post r)
    (k d (funext post.stor) code post.returnData (by omega) le)

end Blanc.Lift.FlatSafeOwner.Live.Vote
