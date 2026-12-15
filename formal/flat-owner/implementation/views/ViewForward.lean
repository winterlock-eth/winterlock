import FlatV.LiveEntry
import FlatV.ViewForwardEncoder
import FlatV.UpdateOpeningLookup

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {f G : Nat} {tag : B256} {S : List B256}

theorem decodeExact (fork : CoveredFork s.benvStat.fork)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255) (width : cdw s 4 < 2^128)
    (len : S.length ≤ 10) :
    SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+125))
      t_2d1b_c74 (.returned (St b (Nat.toB256 (cdw s 4) :: S) M G)) := by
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
  owalk 4
  refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) width) ?_
  owalk 6
  exact rx_ret

private theorem finishRow {r : RowData}
    (fork : CoveredFork s.benvStat.fork) (size : M.size = f+320)
    (layout : f = 448 ∨ f = 768) (frame : RowFrame M f 2048 r) (bounds : Widths r)
    (gas : 4100 ≤ G) :
    Halts prog s (St b [Nat.toB256 f, Nat.toB256 rowSelector] M G) t_035d_c172 := by
  have narrowed : RowFrame M f 288 r :=
    { frame with room := { frame.room with high := by omega } }
  obtain ⟨c,m,g,left,sz,fp,enc⟩ := encodeExact (b := b) (G := G-27) (tag := Nat.toB256 475)
    fork (by omega) size (by omega) narrowed bounds (by omega)
  rw [show G = G-27+27 by omega]
  hwalk 2
  hby rx_mloadN (i' := 64) rfl size (by omega) (by omega) frame.room.free (by wroom)
  hwalk 4
  hby rx_callRet rfl enc
  hpay 20
  hwalk 2
  hby rx_mloadN (i' := 64) rfl sz (by omega) (by omega) fp (by wroom)
  hwalk 4
  exact Halts.returnIn (i' := f+320) (sz' := 288) (by onorm)
    (by onorm; omega) sz (by omega) (by omega)

/-- A zero-value rowAt(uint128) call succeeds for arbitrary storage.
The result includes the all-zero ABI row on either stale branch. -/
theorem rowAt_succeeds (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = rowSelector) (width : cdw s 4 < 2^128)
    (gas : 45000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = abiRow (lookupData (sto b s.currentTarget) (cdw s 4)) ∧
      post.getStor = b.getStor ∧ ∀ out, Exec 0 s b out → out = .ok post := by
  suffices tail : Halts prog s (St b [Nat.toB256 rowSelector] startMem (b.gasLeft - (89+74))) t_034a_c172 by
    obtain ⟨post,⟨run⟩,unique⟩ := Live.succeeds (k := 172) (c := 89) (f := t_034a_c172)
      image fresh fork value (by omega) (by omega) sel (by decide +kernel) rfl (by omega) tail
    obtain ⟨_,stored,output⟩ := rowAt image fresh fork sel run
    exact ⟨post,⟨run⟩,output,stored,unique⟩
  let g := b.gasLeft - (89+74) - 160
  have room : Room startMem 128 (320+(320+(320+2048))) :=
    { startRoom with high := by decide }
  obtain ⟨c,m,h,j,left,_,layout,sz,frame,_,lookup⟩ := Update.lookupAny (b := b) (G := g)
    (tag := Nat.toB256 861) (S := [Nat.toB256 rowSelector])
    fork room (Or.inl ⟨rfl,startSize⟩) width (by decide) (by unfold g; omega)
  rw [show b.gasLeft - (89+74) = g+160 by unfold g; omega]
  hwalk 3
  hby rx_calldatasize (by wroom)
  hwalk 2
  hby rx_callRet rfl (decodeExact fork lo hi width (by decide))
  hwalk 2
  hby rx_callRet rfl lookup
  exact finishRow fork sz layout frame (widths _ _) (by unfold g at left; omega)

end Blanc.Lift.FlatSafeOwner.Views
