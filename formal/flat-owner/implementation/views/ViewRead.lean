import FlatV.ViewForward
import FlatV.ViewPlan
import FlatV.LiveActiveGate

/-! Common single-argument decoding and exact return values for public getters. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def Returns (out : Bytes) (o : Outcome) : Prop :=
  ∃ d, o = .halted d ∧ d.output = out

/-- Dispatch to a getter with a proved return value. Determinism rules out
a different outcome, and the selector class rules out all storage changes. -/
theorem readView {k cost sel : Nat} {f : SFunc} {out : Bytes}
    (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (selector : cdw s 0 / 2^224 = sel)
    (checked : route (Nat.toB256 sel) k 10 tree cost = true) (target : prog[k]? = some f)
    (view : sel ∉ Routes.mutableSelectors) (gas : cost+74 ≤ b.gasLeft)
    (tail : Reaches prog s (St b [Nat.toB256 sel] startMem (b.gasLeft - (cost+74))) f (Returns out)) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ post.output = out ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  obtain ⟨_,⟨d,rfl,output⟩,run⟩ := tail
  have full := dispatched fork value (by omega) (by omega) selector checked target run
  rw [Nat.add_assoc,Nat.sub_add_cancel gas,← St.self fresh.1 fresh.2] at full
  obtain ⟨ex⟩ := lift_exact cert_check jumps_ok image fork.shanghaiOnwards ⟨t_0000_c0,rfl,full⟩
  exact ⟨d,⟨ex⟩,output,Routes.view_storage image fresh fork ex (by rw [selector]; exact view),
    fun _ e => Exec.result_unique e ex⟩

theorem decodeWord (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (len : S.length ≤ 10) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+56))
      t_2b26_c53 (.returned (St b (Nat.toB256 (cdw s 4) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 32)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 6
  rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 4 < 2^256)]
  exact rx_ret

theorem returnBytes {i sz : B256} {p n m : Nat} {out : Bytes}
    (atPos : i.toNat = p) (len : sz.toNat = n) (size : M.size = m)
    (aligned : m%32=0) (inside : p+n ≤ m) (bytes : (M.read p n).1 = out) :
    Reaches prog s (St b (i :: sz :: S) M G) (.last .return_) (Returns out) := by
  refine ⟨_,⟨_,rfl,rfl⟩,rx_return ?_ ?_⟩
  · rw [St.extCost_eq size,atPos,len,memExtSize_of_le aligned inside,Nat.sub_self]
  rw [atPos,len]
  exact bytes

end Blanc.Lift.FlatSafeOwner.Views
