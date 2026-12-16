import FlatV.BuildSteps
import FlatV.InitProfile
import FlatV.InitCheck

/-! Forward runs of the constructor's leaf functions on the success path:
`Profiles.builtin(LEAN_SPHINCS_F)`, `_keep` and `_present`, with their
exact charges. -/
namespace Blanc.Lift.Init.Member
open Jaune Blanc Blanc.Lift OwnerEvm Forward
open _root_.Blanc.Lift.FlatSafeOwner (mword extHash)
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {d : B256} {S : List B256}

/-- `Profiles.builtin(LEAN_SPHINCS_F)` returns 1 for 46 gas. -/
theorem build_builtin (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) :
    SFunc.RunExact prog s (St b (Nat.toB256 Flat.Storage.lsfId :: d :: S) M (G + 46)) t_078d_c20
      (.returned (St b (Nat.toB256 1 :: S) M G)) := by
  have zero := fork.rules_push0
  bwalk 6
  refine rx_bz (by decide) ?_
  bwalk 5
  exact rx_ret

/-- `_keep(LEAN_SPHINCS_F, first)` stores nothing, for 102 gas. -/
theorem build_keep {x : B256} (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 980) :
    SFunc.RunExact prog s (St b (x :: Nat.toB256 Flat.Storage.lsfId :: d :: S) M (G + 102)) t_04d3_c14
      (.returned (St b S M G)) := by
  have zero := fork.rules_push0
  bwalk 4
  refine rx_callRet rfl (build_builtin fork (by simp only [List.length_cons]; omega)) ?_
  bwalk 6
  refine rx_branchTo_succ (j := 7) (by decide) rfl ?_
  bwalk 3
  exact rx_ret

/-- `_present(LEAN_SPHINCS_F, first)` with the verifier's code hash pinned:
it returns 1. EXTCODEHASH charges the account access; the rest is 162 gas. -/
theorem build_presence (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 980) (sz : M.size = 832)
    (dep : mword M 448 = Nat.toB256 verifier) (rt : mword M 480 = Nat.toB256 verifierHash)
    (pin : extHash b (Nat.toB256 verifier).toAdr = Nat.toB256 verifierHash) :
    SFunc.RunExact prog s (St b (Nat.toB256 384 :: Nat.toB256 Flat.Storage.lsfId :: d :: S) M
      (G + (162 + temporalAccountAccessCost b (Nat.toB256 verifier).toAdr))) t_0493_c13
      (.returned (St (temporalAccountAccessBase b (Nat.toB256 verifier).toAdr) (Nat.toB256 1 :: S) M G)) := by
  rw [show G + (162 + temporalAccountAccessCost b (Nat.toB256 verifier).toAdr) =
    G + 28 + temporalAccountAccessCost b (Nat.toB256 verifier).toAdr + 134 by omega]
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  bwalk 5
  refine rx_callRet rfl (build_builtin fork (by simp only [List.length_cons]; omega)) ?_
  bwalk 6
  refine rx_bs (by decide) ?_
  bwalk 4
  rs 480 832 (Nat.toB256 verifierHash) rt
  bwalk 3
  rs 448 832 (Nat.toB256 verifier) dep
  bwalk 5
  refine rx_and (v := Nat.toB256 verifier) (by decide) (by wroom) ?_
  refine rx_codehash fork (by wroom) ?_
  rw [pin]
  refine rx_eq (v := Nat.toB256 1) (by decide) (by wroom) ?_
  bwalk 8
  exact rx_ret

/-- `Profiles.id(first)` of the built-in descriptor at 0x180 is
`LEAN_SPHINCS_F`, for 425 gas; the memory grows to 832 bytes. -/
theorem build_hash (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 1000) (first : First M)
    (sz : M.size = 576) :
    Reaches prog s (St b (Nat.toB256 384 :: d :: S) M (G + 425)) t_03f4_c25
      (fun o => ∃ D, o = .returned D ∧ ∃ m, D = St b (Nat.toB256 Flat.Storage.lsfId :: S) m G ∧
        m.size = 832) := by
  have zero := fork.rules_push0
  have shifts := fork.rules_shifts
  obtain ⟨wf,fp,ad,rt,dep,drt,par,one⟩ := first
  rwalk 3
  frs 64 576 (Nat.toB256 576) fp
  rwalk 8
  fws 608 576 640 9
  rwalk 1
  frs 384 640 (Nat.toB256 lsf.adapter) (by mvalh ad)
  rwalk 11
  fws 640 640 672 6
  rwalk 3
  frs 416 672 (Nat.toB256 lsf.runtime) (by mvalh rt)
  rwalk 7
  fws 672 672 704 6
  rwalk 3
  frs 448 704 (Nat.toB256 lsf.dependency) (by mvalh dep)
  rwalk 8
  fws 704 704 736 7
  rwalk 3
  frs 480 736 (Nat.toB256 lsf.dependencyRuntime) (by mvalh drt)
  rwalk 7
  fws 736 736 768 6
  rwalk 3
  frs 512 768 (Nat.toB256 lsf.parameters) (by mvalh par)
  rwalk 3
  fws 768 768 800 6
  rwalk 3
  frs 544 800 (Nat.toB256 0) (by mvalh one)
  rwalk 5
  fws 800 800 832 6
  rwalk 6
  frs 64 832 (Nat.toB256 576) (by mvalh fp)
  rwalk 6
  fws 576 832 832 3
  rwalk 2
  fws 64 832 832 3
  rwalk 1
  frs 576 832 (Nat.toB256 224) (by mval)
  rwalk 3
  fks 608 224 832 72 (Nat.toB256 Flat.Storage.lsfId) (by
    mem_simp
    decide +kernel)
  rwalk 5
  refine ⟨_,?_,rx_ret⟩
  exact ⟨_,rfl,_,rfl,sz⟩

end Blanc.Lift.Init.Member
