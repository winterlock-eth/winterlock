import FlatV.UpdateValid
import FlatV.UpdateEntry

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f G n pad : Nat} {tag empty issuer : B256}
    {S : List B256} {P : Outcome → Prop}

/-- Only the reusable branch requests possession proof verification. -/
theorem checkHeight (fork : CoveredFork s.benvStat.fork) (fits : Edit.Fits s 68)
    (none : cdw s 196 ≠ 0 → Edit.sliceLen s 292 = 0)
    (stack : S.length ≤ 2) (gas : 300 ≤ G)
    (reuse : ∀ g, cdw s 196 = 0 → G ≤ g+300 →
      Reaches prog s (St b (Nat.toB256 0 :: empty :: issuer :: (args s ++ tag :: S)) M g) t_0f05_c61 P)
    (one : ∀ g, cdw s 196 ≠ 0 → G ≤ g+300 →
      Reaches prog s (St b (Nat.toB256 0 :: empty :: issuer :: (args s ++ tag :: S)) M g) t_0f76_c15 P) :
    Reaches prog s (St b (empty :: issuer :: (args s ++ tag :: S)) M G) t_0eea_c61 P := by
  have push := fork.rules_push0
  have height : cdw s 196 < 256 := fits.depth
  simp only [args,List.cons_append,List.nil_append]
  fpay 300
  fwalk 10
  fby rx_callRet rfl (uint8 (off := 196) fork (by wroom) (by decide) height)
  fwalk 6
  by_cases zero : cdw s 196 = 0
  · fby rx_bz (by rw [zero]; decide)
    exact reuse _ zero (by omega)
  fby rx_bs (by onorm; rw [mask8]; omega)
  fwalk 4
  fby rx_branchTo_succ (j := 15) (g := t_0f76_c15) (by rw [none zero]; decide) rfl
  exact one _ zero (by omega)

theorem candidate (fork : CoveredFork s.benvStat.fork) (room : Room M f (192+n))
    (near : f≤M.size+32) (upper : M.size≤f+63) (aligned : M.size%32=0)
    (hi : f≤80000) (af : (f+pad)%32=0) (small : pad<32)
    (fits : Edit.Fits s 68) (enabled : Enabled s b (cdw s 68))
    (material : cdw s 100 ≠ 0) (nonzero : 0 < cdw s 228) (rights : cdw s 228 ≤ 32)
    (kind : EnrollmentKind s b 68) (none : cdw s 196 ≠ 0 → Edit.sliceLen s 292 = 0)
    (stack : S.length ≤ 2) (gas : 51000 ≤ G)
    (tail : ∀ c m g, G ≤ g+51000 → c.state=b.state → m.size=f+192+pad →
      Room m (f+192) n → Keeps M m f →
      Reaches prog s (St c (Nat.toB256 0 :: empty :: issuer :: (args s ++ tag :: S)) m g)
        (if cdw s 196 = 0 then t_0f05_c61 else t_0f76_c15) P) :
    Reaches prog s (St b (empty :: issuer :: (args s ++ tag :: S)) M G) t_0ee1_c61 P := by
  obtain ⟨c,m,h,cost,state,size,rm,kept,checked⟩ :=
    valid (G := G-18) (tag := Nat.toB256 3818) (S := empty :: issuer :: (args s ++ tag :: S))
      fork room near upper aligned hi af small fits enabled material nonzero rights kind
      (by simp only [args,List.length_append,List.length_cons,List.length_nil]; omega) (by omega)
  simp only [args,List.cons_append,List.nil_append] at checked ⊢
  rw [show G = G-18+18 by omega]
  fwalk 4
  fby rx_callRet rfl checked
  refine checkHeight fork fits none stack (by omega) ?_ ?_
  · intro g eq left
    have result := tail c m g (by omega) state size rm kept
    rwa [ite_eq_left eq] at result
  · intro g ne left
    have result := tail c m g (by omega) state size rm kept
    rwa [ite_eq_right ne] at result

end Blanc.Lift.FlatSafeOwner.Live.Update
