import FlatV.InitProfile
import FlatV.LiveCode

namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Flat.Storage FlatSafeOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag z : B256}
    {S : List B256} {p : Profile}

private theorem maskAddress {x : Nat} (bound : x < 2^160) :
    (((Bytes.toB256 [1] <<< (Bytes.toB256 [160]).toNat) - Bytes.toB256 [1]) &&&
      Nat.toB256 x) = Nat.toB256 x := by
  change Nat.toB256 (2^160-1) &&& Nat.toB256 x = Nat.toB256 x
  rw [and_eq,Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),
    Nat.mod_eq_of_lt (by omega : x < 2^256),Nat.and_comm,and_low_mask,Nat.mod_eq_of_lt bound]

private theorem iszero {x : B256} (ne : x ≠ 0) : B256.eqCheck x 0 = 0 := by
  unfold B256.eqCheck
  rw [ite_eq_right ne]

private theorem code_size {a : Adr} {h : B256} (existsCode : CodeMatches b a h)
    (bound : (b.getCode a).size < 2^256) : Nat.toB256 (b.getCode a).size ≠ 0 := by
  rw [Ne,toB256_eq_zero_iff,Nat.mod_eq_of_lt bound]
  exact existsCode.1

private theorem finish :
    SFunc.RunExact cert.prog s (St b (Nat.toB256 1 :: z :: Nat.toB256 384 :: tag :: S) M (G+19))
      t_02f8_c5 (.returned (St b (Nat.toB256 1 :: S) M G)) := by
  unfold t_02f8_c5
  owalk 5
  exact rx_ret

private theorem noDep (size : M.size = 576) (fields : Config.ProfileAt M 384 p)
    (room : S.length ≤ 10) (empty : Nat.toB256 p.dependencyRuntime = 0) :
    SFunc.RunExact cert.prog s (St b (z :: Nat.toB256 384 :: tag :: S) M (G+35))
      t_02f1_c3 (.returned (St b (Nat.toB256 1 :: S) M G)) := by
  unfold t_02f1_c3
  owalk 4
  refine rx_mloadN (M := M) (i' := 480) (v := 0) (by onorm) size (by decide) (by decide)
    (fields.dependencyRuntime.trans empty) (by wroom) ?_
  refine rx_iszero (v := Nat.toB256 1) rfl (by wroom) ?_
  exact finish

private theorem withDep (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fields : Config.ProfileAt M 384 p)
    (room : S.length ≤ 10)
    (dep : CodeMatches b (Nat.toB256 p.dependency).toAdr (Nat.toB256 p.dependencyRuntime))
    (bound : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256) :
    let a := (Nat.toB256 p.dependency).toAdr
    SFunc.RunExact cert.prog s (St b (z :: Nat.toB256 384 :: tag :: S) M
      (G+203+temporalAccountAccessCost b a+30)) t_02bf_c3
      (.returned (St (temporalAccountAccessBase b a) (Nat.toB256 1 :: S) M G)) := by
  have shift := fork.rules_shifts
  dsimp only
  unfold t_02bf_c3
  owalk 3
  refine rx_mloadN (M := M) (i' := 448) (v := Nat.toB256 p.dependency) (by onorm)
    size (by decide) (by decide) fields.dependency (by wroom) ?_
  owalk 5
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (iszero (code_size dep bound)) (by wroom) ?_
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_02d6_c3
  owalk 4
  refine rx_mloadN (M := M) (i' := 480) (v := Nat.toB256 p.dependencyRuntime) (by onorm)
    size (by decide) (by decide) fields.dependencyRuntime (by wroom) ?_
  owalk 3
  refine rx_mloadN (M := M) (i' := 448) (v := Nat.toB256 p.dependency) (by onorm)
    size (by decide) (by decide) fields.dependency (by wroom) ?_
  owalk 5
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  refine Live.rx_hash_after_size fork (by wroom) dep ?_
  refine rx_eq (v := Nat.toB256 1) (by unfold B256.eqCheck; rw [ite_eq_left rfl]; rfl) (by wroom) ?_
  unfold t_02ec_c4
  owalk 2
  exact rx_jump (j := 5) (g := t_02f8_c5) rfl (finish)

private theorem chooseDep {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fields : Config.ProfileAt M 384 p)
    (room : S.length ≤ 10)
    (tail : SFunc.RunExact cert.prog s (St b (z :: Nat.toB256 384 :: tag :: S) M G)
      (if Nat.toB256 p.dependency = 0 then t_02f1_c3 else t_02bf_c3) o) :
    SFunc.RunExact cert.prog s (St b (Nat.toB256 1 :: z :: Nat.toB256 384 :: tag :: S) M (G+68))
      t_02a4_c3 o := by
  have shift := fork.rules_shifts
  unfold t_02a4_c3
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_02ab_c3
  owalk 4
  refine rx_mloadN (M := M) (i' := 448) (v := Nat.toB256 p.dependency) (by onorm)
    size (by decide) (by decide) fields.dependency (by wroom) ?_
  owalk 5
  refine rx_and (maskAddress fields.dependencyBound) (by wroom) ?_
  owalk 2
  split at tail
  · rename_i eq
    exact rx_bs (by rw [eq]; decide) tail
  · exact rx_bz (iszero (by assumption)) tail

private theorem probeAdapter {o : Outcome} (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fields : Config.ProfileAt M 384 p)
    (room : S.length ≤ 10)
    (matchCode : CodeMatches b (Nat.toB256 p.adapter).toAdr (Nat.toB256 p.runtime))
    (bound : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (tail : SFunc.RunExact cert.prog s (St (temporalAccountAccessBase b (Nat.toB256 p.adapter).toAdr)
      (Nat.toB256 1 :: 0 :: Nat.toB256 384 :: tag :: S) M G) t_02a4_c3 o) :
    SFunc.RunExact cert.prog s (St b (Nat.toB256 384 :: tag :: S) M
      (G+166+temporalAccountAccessCost b (Nat.toB256 p.adapter).toAdr+30)) t_027a_c8 o := by
  have shift := fork.rules_shifts
  have push := fork.rules_push0
  unfold t_027a_c8
  owalk 2
  refine rx_mloadN (M := M) (i' := 384) (v := Nat.toB256 p.adapter) rfl
    size (by decide) (by decide) fields.adapter (by wroom) ?_
  owalk 7
  refine rx_and (maskAddress fields.adapterBound) (by wroom) ?_
  refine rx_extcodesize fork (by wroom) ?_
  refine rx_iszero (iszero (code_size matchCode bound)) (by wroom) ?_
  owalk 4
  refine rx_btz (by decide) ?_
  unfold t_0291_c8
  owalk 4
  refine rx_mloadN (M := M) (i' := 416) (v := Nat.toB256 p.runtime) (by onorm)
    size (by decide) (by decide) fields.runtime (by wroom) ?_
  owalk 1
  refine rx_mloadN (M := M) (i' := 384) (v := Nat.toB256 p.adapter) rfl
    size (by decide) (by decide) fields.adapter (by wroom) ?_
  owalk 5
  refine rx_and (maskAddress fields.adapterBound) (by wroom) ?_
  refine Live.rx_hash_after_size fork (by wroom) matchCode ?_
  exact rx_eq (v := Nat.toB256 1) (by unfold B256.eqCheck; rw [ite_eq_left rfl]; rfl)
    (by wroom) tail

private theorem access_le (b : Devm) (a : Adr) : temporalAccountAccessCost b a ≤ 2600 := by
  unfold temporalAccountAccessCost
  split <;> decide

/-- The constructor checks the adapter and, when present, its dependency.
Each hash probe follows a size probe of the same address. Both calls to
EXTCODESIZE may be cold. All loads are within the decoded profile. -/
theorem build_presence (fork : CoveredFork s.benvStat.fork)
    (size : M.size = 576) (fields : Config.ProfileAt M 384 p) (matchCode : ProfileMatches b p)
    (adapter : (b.getCode (Nat.toB256 p.adapter).toAdr).size < 2^256)
    (dep : (b.getCode (Nat.toB256 p.dependency).toAdr).size < 2^256)
    (room : S.length ≤ 10) (gas : 11000 ≤ G) :
    ∃ u g, u.state = b.state ∧ g ≥ G-11000 ∧
      SFunc.RunExact cert.prog s (St b (Nat.toB256 384 :: tag :: S) M G) t_027a_c8
        (.returned (St u (Nat.toB256 1 :: S) M g)) := by
  let a := (Nat.toB256 p.adapter).toAdr
  let v := temporalAccountAccessBase b a
  let d := (Nat.toB256 p.dependency).toAdr
  have state : v.state = b.state := temporalAccountAccessBase_state ..
  have first := access_le b a
  have second := access_le v d
  obtain ⟨matched,none|some⟩ := matchCode
  · let g := G-(35+68+166+temporalAccountAccessCost b a+30)
    refine ⟨v,g,state,by unfold g; omega,?_⟩
    rw [show G = g+35+68+166+temporalAccountAccessCost b a+30 by unfold g; omega]
    refine probeAdapter fork size fields room matched adapter (chooseDep fork size fields room ?_)
    rw [ite_eq_left none.1]
    exact noDep size fields room none.2
  let g := G-(203+temporalAccountAccessCost v d+30+68+166+temporalAccountAccessCost b a+30)
  refine ⟨temporalAccountAccessBase v d,g,(temporalAccountAccessBase_state ..).trans state,
    by unfold g; omega,?_⟩
  rw [show G = g+203+temporalAccountAccessCost v d+30+68+166+temporalAccountAccessCost b a+30
    by unfold g; omega]
  refine probeAdapter fork size fields room matched adapter (chooseDep fork size fields room ?_)
  rw [ite_eq_right some.1]
  have code : v.getCode d = b.getCode d := by unfold Devm.getCode Devm.getAcct; rw [state]
  exact withDep fork size fields room (code_transport state.symm some.2) (by change (v.getCode d).size < _; rw [code]; exact dep)

end Blanc.Lift.Init.Member
