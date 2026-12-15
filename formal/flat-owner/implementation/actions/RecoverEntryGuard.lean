import FlatV.RecoverEntryDistinct
import FlatV.LiveActiveGate

namespace Blanc.Lift.FlatSafeOwner.Live.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {f pad n p G : Nat} {tag : B256}
    {S : List B256} {P : Outcome → Prop}

private theorem readEra (fork : CoveredFork s.benvStat.fork) (stack : S.length ≤ 24)
    (era : cdw s 36 < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 36 :: Nat.toB256 68 :: tag :: S) M (G+125))
      t_2e23_c68 (.returned (St b (Nat.toB256 (cdw s 36) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 6
  refine rx_slt (v:=0) (by decide) (by wroom) ?_
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg64 (off:=36) (by wroom) (by decide) era) ?_
  owalk 6
  exact rx_ret

private theorem checkEra (fork : CoveredFork s.benvStat.fork)
    (next : words s b 0 % 2^64 < cdw s 36) (era : cdw s 36 < 2^64)
    (step : cdw s 36 - words s b 0 % 2^64 ≤ 2^32)
    (stack : S.length ≤ 2) (gas : 6000 ≤ G)
    (tail : ∀ g, G ≤ g+6000 →
      Reaches prog s (St (afterSload s (afterSload s b 0) 0)
        (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M g) t_0b62_c10 P) :
    Reaches prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0ad3_c71 P := by
  have push := fork.rules_push0
  simp only [Reset.args,List.cons_append,List.nil_append]
  fpay 10
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 500
  fwalk 8
  fby rx_callRet rfl (readEra fork (by wroom) era)
  fwalk 7
  fby rx_btz (by onorm; simp only [mask64]; unfold words at next; omega)
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 500
  fwalk 10
  fby rx_callRet rfl (readEra fork (by wroom) era)
  fwalk 8
  fby rx_bs (by onorm; simp only [mask64]; unfold words at next step; omega)
  exact tail _ (by omega)

theorem guard (fork : CoveredFork s.benvStat.fork) (rm : Room M f 2048)
    (sz : M.size=f) (al : f%32=0) (low : 768 ≤ f)
    (ptr : mword M 448 = Nat.toB256 576)
    (id : mword M 576 = Nat.toB256 (stored s b (cdw s 4)).id)
    (material : mword M 608 = Nat.toB256 (stored s b (cdw s 4)).material)
    (next : words s b 0 % 2^64 < cdw s 36) (era : cdw s 36 < 2^64)
    (step : cdw s 36 - words s b 0 % 2^64 ≤ 2^32)
    (nz : cdw s 132 ≠ 0) (reuse : words s b (mapSlot (cdw s 100) 4 + 5) % 256 = 0)
    (different : (stored s b (cdw s 4)).id ≠ cdw s 100 ∨
      (stored s b (cdw s 4)).material ≠ cdw s 132)
    (stack : S.length ≤ 2) (gas : 15000 ≤ G)
    (tail : ∀ u m g, u.state=b.state → G ≤ g+15000 → Room m f 2048 → m.size=f → Keeps M m f →
      Reaches prog s (St u (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) m g) t_0be0_c12 P) :
    Reaches prog s (St b (Nat.toB256 448 :: (Reset.args s ++ tag :: S)) M G) t_0ad3_c71 P := by
  have push := fork.rules_push0
  have lo : 96 ≤ M.size := by omega
  have aligned : M.size%32=0 := by omega
  refine checkEra fork next era step stack (by omega) ?_
  intro g cost
  simp only [Reset.args,List.cons_append,List.nil_append]
  fpay 500
  fwalk 8
  fby rx_btz (by onorm; have := cdw_lt s 132; omega)
  fwalk 9
  rw [show Sevm.dataWord s (Nat.toB256 36 + Bytes.toB256 [64]) = Nat.toB256 (cdw s 100) by
    change Sevm.dataWord s (Nat.toB256 100) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 100<2^256)]]
  scratch0 aligned, lo
  fwalk 2
  scratch32 aligned, lo
  scratchK aligned, lo, cdw s 100, 4
  fwalk 2
  refine Reaches.sload fork (by omega) (by wroom) fun _ _ _ => ?_
  fpay 80
  fwalk 5
  fby rx_btz (by onorm; rw [mask8,Nat.add_comm 5]; unfold words at reuse; rw [reuse])
  obtain ⟨len,sp,keep⟩ := scratchFrame (u:=Nat.toB256 (cdw s 100)) (v:=Nat.toB256 4) rm lo
  refine differentKey (by omega) (by omega) ((keep 448 (by decide) (by omega)).trans ptr)
    ?_ ?_ ?_ stack (by omega) ?_
  · simpa only [stored,rowData,words,sto_afterSload] using (keep 576 (by decide) (by omega)).trans id
  · simpa only [stored,rowData,words,sto_afterSload] using (keep 608 (by decide) (by omega)).trans material
  · simpa only [stored,rowData,words,sto_afterSload] using different
  intro g cost
  exact tail _ _ _ (by simp only [loadedState]) (by omega) sp (by omega) keep

end Blanc.Lift.FlatSafeOwner.Live.Recover
