import FlatV.LivePresence

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Live Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag z : B256}
    {S : List B256} {p : Profile}

private theorem rejected :
    SFunc.RunExact prog s (St b (Nat.toB256 0 :: z :: Nat.toB256 128 :: tag :: S) M (G+19))
      t_0855_c7 (.returned (St b (Nat.toB256 0 :: S) M G)) := by
  owalk 5
  exact rx_ret

private theorem failedAdapter (room : S.length ≤ 64) :
    SFunc.RunExact prog s (St b (Nat.toB256 0 :: 0 :: Nat.toB256 128 :: tag :: S) M (G+39))
      t_15de_c23 (.returned (St b (Nat.toB256 0 :: S) M G)) := by
  owalk 4
  exact rx_branchTo_succ (by decide) rfl rejected

/-- An empty account stops the adapter check before EXTCODEHASH. -/
private theorem missingAdapter (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 320) (fields : Config.ProfileAt M 128 p) (room : S.length ≤ 64)
    (empty : (b.getCode (Nat.toB256 p.adapter).toAdr).size = 0) :
    let a := (Nat.toB256 p.adapter).toAdr
    SFunc.RunExact prog s (St b (Nat.toB256 128 :: tag :: S) M
      (G+64+temporalAccountAccessCost b a+18)) t_159a_c102
      (.returned (St (temporalAccountAccessBase b a) (Nat.toB256 0 :: S) M G)) := by
  have push := fork.rules_push0
  dsimp only
  owalk 2
  refine rx_mloadN (i' := 128) rfl size rfl (by decide) fields.adapter (by wroom) ?_
  owalk 3
  refine rx_and (maskAddress fields.adapterBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (v := Nat.toB256 1) (by rw [empty]; rfl) (by wroom) ?_
  owalk 4
  exact rx_branchTo_succ (by decide) rfl (failedAdapter room)

private theorem missingDependency (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 320) (fields : Config.ProfileAt M 128 p) (room : S.length ≤ 64)
    (empty : (b.getCode (Nat.toB256 p.dependency).toAdr).size = 0) :
    let a := (Nat.toB256 p.dependency).toAdr
    SFunc.RunExact prog s (St b (z :: Nat.toB256 128 :: tag :: S) M
      (G+56+temporalAccountAccessCost b a+18)) t_1606_c23
      (.returned (St (temporalAccountAccessBase b a) (Nat.toB256 0 :: S) M G)) := by
  dsimp only
  owalk 3
  refine rx_mloadN (i' := 192) rfl size rfl (by decide) fields.dependency (by wroom) ?_
  ostep
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (v := Nat.toB256 1) (by rw [empty]; rfl) (by wroom) ?_
  owalk 4
  refine rx_branchTo_succ (g := t_164d_c24) (by decide) rfl ?_
  owalk 2
  exact rx_jump (j := 7) rfl rejected

private theorem changed {a : Adr} {expected : B256}
    (bad : ¬ CodeMatches b a expected) (someCode : (b.getCode a).size ≠ 0) :
    ∃ actual, CodeMatches b a actual ∧ B256.eqCheck actual expected = Nat.toB256 0 := by
  refine ⟨_,⟨someCode,rfl⟩,?_⟩
  unfold B256.eqCheck
  rw [ite_eq_right (fun h => bad ⟨someCode,h⟩)]
  rfl

/-- Every failure of the profile predicate returns zero. This includes
a stray hash for a zero dependency and both missing and changed code. -/
theorem presenceMiss (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 320) (fields : Config.ProfileAt M 128 p) (bad : ¬ ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : CodeMatches b (Nat.toB256 p.adapter).toAdr (Nat.toB256 p.runtime) →
      Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (room : S.length ≤ 64) (gas : 11000 ≤ G) :
    ∃ u g, g ≥ G-11000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 128 :: tag :: S) M G) t_159a_c102
        (.returned (St u (Nat.toB256 0 :: S) M g)) := by
  let a := (Nat.toB256 p.adapter).toAdr
  let v := temporalAccountAccessBase b a
  let d := (Nat.toB256 p.dependency).toAdr
  have state : v.state = b.state := temporalAccountAccessBase_state ..
  have first := access_le b a
  have second := access_le v d
  by_cases matched : CodeMatches b a (Nat.toB256 p.runtime)
  · have eq : B256.eqCheck (Nat.toB256 p.runtime) (Nat.toB256 p.runtime) = Nat.toB256 1 := by
      unfold B256.eqCheck; rw [ite_eq_left rfl]; rfl
    by_cases zero : Nat.toB256 p.dependency = 0
    · have stray : Nat.toB256 p.dependencyRuntime ≠ 0 :=
        fun h => bad ⟨matched,Or.inl ⟨zero,h⟩⟩
      let g := G-(26+56+154+temporalAccountAccessCost b a+18)
      refine ⟨v,g,by unfold g; omega,?_⟩
      rw [show G = g+26+56+154+temporalAccountAccessCost b a+18 by unfold g; omega]
      refine probeAdapter fork size rfl le_rfl (by decide) fields room matched eq adapter
        (chooseDep size rfl le_rfl (by decide) fields room ?_)
      rw [ite_eq_left zero]
      exact noDep size rfl le_rfl (by decide) fields room
        (by unfold B256.eqCheck; rw [ite_eq_right stray]; rfl)
    have wrong : ¬ CodeMatches v d (Nat.toB256 p.dependencyRuntime) :=
      fun h => bad ⟨matched,Or.inr ⟨zero,code_transport state h⟩⟩
    by_cases empty : (v.getCode d).size = 0
    · let g := G-(56+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18)
      refine ⟨temporalAccountAccessBase v d,g,by unfold g; omega,?_⟩
      rw [show G = g+56+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18
        by unfold g; omega]
      refine probeAdapter fork size rfl le_rfl (by decide) fields room matched eq adapter
        (chooseDep size rfl le_rfl (by decide) fields room ?_)
      rw [ite_eq_right zero]
      exact missingDependency fork size fields room empty
    obtain ⟨_,actual,ne⟩ := changed wrong empty
    let g := G-(191+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18)
    refine ⟨temporalAccountAccessBase v d,g,by unfold g; omega,?_⟩
    rw [show G = g+191+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18
      by unfold g; omega]
    refine probeAdapter fork size rfl le_rfl (by decide) fields room matched eq adapter
      (chooseDep size rfl le_rfl (by decide) fields room ?_)
    rw [ite_eq_right zero]
    have code : v.getCode d = b.getCode d := by unfold Devm.getCode Devm.getAcct; rw [state]
    exact withDep fork size rfl le_rfl (by decide) fields room actual ne
      (by change (v.getCode d).size < _; rw [code]; exact dep matched zero)
  by_cases empty : (b.getCode a).size = 0
  · let g := G-(64+temporalAccountAccessCost b a+18)
    refine ⟨v,g,by unfold g; omega,?_⟩
    rw [show G = g+64+temporalAccountAccessCost b a+18 by unfold g; omega]
    exact missingAdapter fork size fields room empty
  obtain ⟨_,actual,ne⟩ := changed matched empty
  let g := G-(39+154+temporalAccountAccessCost b a+18)
  refine ⟨v,g,by unfold g; omega,?_⟩
  rw [show G = g+39+154+temporalAccountAccessCost b a+18 by unfold g; omega]
  exact probeAdapter fork size rfl le_rfl (by decide) fields room actual ne adapter (failedAdapter room)

end Blanc.Lift.FlatSafeOwner.Views
