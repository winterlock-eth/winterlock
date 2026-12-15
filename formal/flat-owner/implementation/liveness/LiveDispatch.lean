import FlatV.LiveSwitch
import FlatV.Dispatch
import Blanc.ExecDeterminism

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1500000

def tree : SFunc :=
  match t_0019_c0 with
  | .next _ (.next _ (.next _ (.next _ t))) => t
  | _ => .ret

def startMem := Mem.empty.write 64 (Nat.toB256 128).toBytes

variable {s : Sevm} {b : Devm} {G k c sel : Nat} {f : SFunc} {o : Outcome}

theorem dispatched (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256) (selector : cdw s 0 / 2^224 = sel)
    (checked : route (Nat.toB256 sel) k 10 tree c = true) (target : prog[k]? = some f)
    (tail : SFunc.RunExact prog s (St b [Nat.toB256 sel] startMem G) f o) :
    SFunc.RunExact prog s (St b [] Mem.empty (G+c+74)) t_0000_c0 o := by
  have push := fork.rules_push0
  have shift := fork.rules_shifts
  unfold t_0000_c0
  owalk 2
  refine rx_mstoreN (n := 0) (c := 12) rfl rfl (by decide) rfl ?_
  owalk 4
  rw [value]
  refine rx_bs (by decide) ?_
  unfold t_000f_c0
  owalk 3
  refine rx_calldatasize (by wroom) ?_
  owalk 2
  refine rx_bz (by onorm; omega) ?_
  unfold t_0019_c0
  owalk 4
  onorm
  simp only [Nat.reducePow] at selector
  rw [selector]
  exact routed checked target tail

/-- The selected entry consumes its own JUMPDEST. All gas spent before
that instruction is accounted for here. -/
theorem succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 4 ≤ s.data.length) (hi : s.data.length < 2^256) (selector : cdw s 0 / 2^224 = sel)
    (checked : route (Nat.toB256 sel) k 10 tree c = true) (target : prog[k]? = some f)
    (gas : c+74 ≤ b.gasLeft)
    (tail : Halts prog s (St b [Nat.toB256 sel] startMem (b.gasLeft - (c+74))) f) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  obtain ⟨post,run⟩ := tail
  have full := dispatched fork value lo hi selector checked target run
  rw [Nat.add_assoc,Nat.sub_add_cancel gas,← St.self fresh.1 fresh.2] at full
  obtain ⟨ex⟩ := lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩
  exact ⟨post,⟨ex⟩,fun _ e => Exec.result_unique e ex⟩

/-- Each selector of the deployed ABI reaches a checked entry with at
most 228 gas spent, before executing the first instruction of the body. -/
def costs : List (Nat × Nat) := [
  (181,91), (182,113), (183,135), (178,90), (179,112), (180,134),
  (175,90), (176,112), (177,134), (172,89), (173,111), (174,133),
  (169,90), (170,112), (171,134), (166,89), (167,111), (168,133),
  (163,89), (164,111), (165,133), (159,88), (160,110), (161,132), (162,154)]

theorem routes_checked : selectors.length = costs.length ∧
    (selectors.zip costs).all (fun (v,k,c) => route (Nat.toB256 v) k 10 tree c &&
      decide (c+74 ≤ 228) && decide (k < prog.length)) = true := by decide +kernel

end Blanc.Lift.FlatSafeOwner.Live
