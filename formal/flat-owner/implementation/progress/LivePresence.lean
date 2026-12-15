import FlatV.ConfigProfile
import FlatV.LiveCode

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G n f : Nat} {tag z : B256}
    {S : List B256} {p : Profile}

theorem maskAddress {x : Nat} (bound : x < 2^160) :
    (Nat.toB256 (2^160-1) &&& Nat.toB256 x) = Nat.toB256 x := by
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt bound]

private theorem iszero {x : B256} (ne : x ≠ 0) : B256.eqCheck x 0 = 0 := by
  unfold B256.eqCheck
  rw [ite_eq_right ne]

private theorem code_size {a : Adr} {h : B256} (existsCode : CodeMatches b a h)
    (bound : (b.getCode a).size < 2^256) : Nat.toB256 (b.getCode a).size ≠ 0 := by
  rw [Ne,toB256_eq_zero_iff,Nat.mod_eq_of_lt bound]
  exact existsCode.1

private theorem finish {answer : B256} :
    SFunc.RunExact prog s (St b (answer :: z :: Nat.toB256 f :: tag :: S) M (G+19))
      t_082b_c6 (.returned (St b (answer :: S) M G)) := by
  unfold t_082b_c6
  owalk 5
  exact rx_ret

theorem noDep {answer : B256} (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p)
    (room : S.length ≤ 64) (check : B256.eqCheck (Nat.toB256 p.dependencyRuntime) 0 = answer) :
    SFunc.RunExact prog s (St b (z :: Nat.toB256 f :: tag :: S) M (G+26))
      t_1575_c22 (.returned (St b (answer :: S) M G)) := by
  unfold t_1575_c22
  owalk 4
  refine rx_mloadN (M := M) (i' := f+96) (by onorm; omega) size aligned (by omega)
    fields.dependencyRuntime (by wroom) ?_
  refine rx_iszero check (by wroom) ?_
  ostep
  exact rx_ret

theorem withDep {actual answer : B256} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p)
    (room : S.length ≤ 64)
    (dep : CodeMatches b (Nat.toB256 p.dependency).toAdr actual)
    (check : B256.eqCheck actual (Nat.toB256 p.dependencyRuntime) = answer)
    (lim : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256) :
    let a := (Nat.toB256 p.dependency).toAdr
    SFunc.RunExact prog s (St b (z :: Nat.toB256 f :: tag :: S) M
      (G+191+temporalAccountAccessCost b a+18)) t_1529_c22
      (.returned (St (temporalAccountAccessBase b a) (answer :: S) M G)) := by
  dsimp only
  unfold t_1529_c22
  owalk 3
  refine rx_mloadN (M := M) (i' := f+64) (v := Nat.toB256 p.dependency) (by onorm)
    size aligned (by omega) fields.dependency (by wroom) ?_
  ostep
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (iszero (code_size dep lim)) (by wroom) ?_
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_154d_c22
  owalk 4
  refine rx_mloadN (M := M) (i' := f+96) (v := Nat.toB256 p.dependencyRuntime) (by onorm; omega)
    size aligned (by omega) fields.dependencyRuntime (by wroom) ?_
  owalk 3
  refine rx_mloadN (M := M) (i' := f+64) (v := Nat.toB256 p.dependency) (by onorm; omega)
    size aligned (by omega) fields.dependency (by wroom) ?_
  ostep
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  refine Live.rx_hash_after_size fork (by wroom) dep ?_
  refine rx_eq check (by wroom) ?_
  unfold t_1570_c23
  owalk 2
  exact rx_jump (j := 6) (g := t_082b_c6) rfl (finish)

theorem chooseDep {o : Outcome}
    (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p)
    (room : S.length ≤ 64)
    (tail : SFunc.RunExact prog s (St b (z :: Nat.toB256 f :: tag :: S) M G)
      (if Nat.toB256 p.dependency = 0 then t_1575_c22 else t_1529_c22) o) :
    SFunc.RunExact prog s (St b (Nat.toB256 1 :: z :: Nat.toB256 f :: tag :: S) M (G+56))
      t_1501_c22 o := by
  unfold t_1501_c22
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_1508_c22
  owalk 4
  refine rx_mloadN (M := M) (i' := f+64) (v := Nat.toB256 p.dependency) (by onorm)
    size aligned (by omega) fields.dependency (by wroom) ?_
  ostep
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  owalk 2
  split at tail
  · rename_i eq
    exact rx_bs (by rw [eq]; decide) tail
  · exact rx_bz (iszero (by assumption)) tail

theorem probeAdapter {o : Outcome} {actual answer : B256} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p)
    (room : S.length ≤ 64)
    (matchCode : CodeMatches b (Nat.toB256 p.adapter).toAdr actual)
    (check : B256.eqCheck actual (Nat.toB256 p.runtime) = answer)
    (lim : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (tail : SFunc.RunExact prog s (St (temporalAccountAccessBase b (Nat.toB256 p.adapter).toAdr)
      (answer :: 0 :: Nat.toB256 f :: tag :: S) M G) t_1501_c22 o) :
    SFunc.RunExact prog s (St b (Nat.toB256 f :: tag :: S) M
      (G+154+temporalAccountAccessCost b (Nat.toB256 p.adapter).toAdr+18)) t_14bd_c101 o := by
  have push := fork.rules_push0
  unfold t_14bd_c101
  owalk 2
  refine rx_mloadN (M := M) (i' := f) (v := Nat.toB256 p.adapter)
    (by rw [toNat_toB256',Nat.mod_eq_of_lt (by omega : f < 2^256)])
    size aligned (by omega) fields.adapter (by wroom) ?_
  owalk 3
  refine rx_and (maskAddress fields.adapterBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (iszero (code_size matchCode lim)) (by wroom) ?_
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_14e1_c101
  owalk 4
  refine rx_mloadN (M := M) (i' := f+32) (v := Nat.toB256 p.runtime) (by onorm)
    size aligned (by omega) fields.runtime (by wroom) ?_
  owalk 1
  refine rx_mloadN (M := M) (i' := f) (v := Nat.toB256 p.adapter)
    (by rw [toNat_toB256',Nat.mod_eq_of_lt (by omega : f < 2^256)])
    size aligned (by omega) fields.adapter (by wroom) ?_
  ostep
  refine rx_and (maskAddress fields.adapterBound) (by wroom) ?_
  refine Live.rx_hash_after_size fork (by wroom) matchCode ?_
  exact rx_eq check
    (by wroom) tail

private theorem eqSelf (v : B256) : B256.eqCheck v v = Nat.toB256 1 := by
  unfold B256.eqCheck
  rw [ite_eq_left rfl]
  rfl

theorem access_le (b : Devm) (a : Adr) : temporalAccountAccessCost b a ≤ 2600 := by
  unfold temporalAccountAccessCost
  split <;> decide

/-- The runtime checks the adapter and, when present, its dependency.
Each hash probe follows a size probe of the same address. Both calls to
EXTCODESIZE may be cold. All loads are within the decoded profile. -/
theorem presence_if (fork : CoveredFork s.benvStat.fork)
    (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : Nat.toB256 p.dependency ≠ 0 → (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (room : S.length ≤ 64) (gas : 11000 ≤ G) :
    ∃ u g, u.state = b.state ∧ g ≥ G-11000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 f :: tag :: S) M G) t_14bd_c101
        (.returned (St u (Nat.toB256 1 :: S) M g)) := by
  let a := (Nat.toB256 p.adapter).toAdr
  let v := temporalAccountAccessBase b a
  let d := (Nat.toB256 p.dependency).toAdr
  have state : v.state = b.state := temporalAccountAccessBase_state ..
  have first := access_le b a
  have second := access_le v d
  obtain ⟨matched,none|some⟩ := matchCode
  · let g := G-(26+56+154+temporalAccountAccessCost b a+18)
    refine ⟨v,g,state,by unfold g; omega,?_⟩
    rw [show G = g+26+56+154+temporalAccountAccessCost b a+18 by unfold g; omega]
    refine probeAdapter fork size aligned inside bound fields room matched (eqSelf _) adapter (chooseDep size aligned inside bound fields room ?_)
    rw [ite_eq_left none.1]
    exact noDep size aligned inside bound fields room (by rw [none.2]; rfl)
  let g := G-(191+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18)
  refine ⟨temporalAccountAccessBase v d,g,(temporalAccountAccessBase_state ..).trans state,
    by unfold g; omega,?_⟩
  rw [show G = g+191+temporalAccountAccessCost v d+18+56+154+temporalAccountAccessCost b a+18
    by unfold g; omega]
  refine probeAdapter fork size aligned inside bound fields room matched (eqSelf _) adapter (chooseDep size aligned inside bound fields room ?_)
  rw [ite_eq_right some.1]
  have code : v.getCode d = b.getCode d := by unfold Devm.getCode Devm.getAcct; rw [state]
  exact withDep fork size aligned inside bound fields room (code_transport state.symm some.2) (eqSelf _) (by change (v.getCode d).size < _; rw [code]; exact dep some.1)

theorem presence (fork : CoveredFork s.benvStat.fork)
    (size : M.size = n) (aligned : n % 32 = 0) (inside : f+192 ≤ n)
    (bound : n < 2^256) (fields : Config.ProfileAt M f p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (room : S.length ≤ 64) (gas : 11000 ≤ G) :
    ∃ u g, u.state = b.state ∧ g ≥ G-11000 ∧
      SFunc.RunExact prog s (St b (Nat.toB256 f :: tag :: S) M G) t_14bd_c101
        (.returned (St u (Nat.toB256 1 :: S) M g)) := by
  exact presence_if fork size aligned inside bound fields matchCode adapter (fun _ => dep) room gas

end Blanc.Lift.FlatSafeOwner.Live
