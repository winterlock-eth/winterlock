import FlatV.LiveDecode
import FlatV.LiveRowWrite
import FlatV.ConfigBegin
import FlatV.BuildAdvanceErase

namespace Blanc.Lift.FlatSafeOwner.Live.Catalog
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {s : Sevm} {b : Devm} {M : Mem} {f x G : Nat} {tag : B256}
    {S : List B256}

theorem arg160 (width : x < 2^160) (stack : S.length ≤ 40) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: tag :: S) M (G+40)) t_2a7e_c132
      (.returned (St b S M G)) := by
  owalk 3
  refine rx_and (v := Nat.toB256 x) ?_ (by wroom) ?_
  · change Nat.toB256 x &&& Nat.toB256 (2^160-1) = _
    rw [and_eq,Nat.mod_eq_of_lt (by omega : x < 2^256),
      Nat.mod_eq_of_lt (by decide : 2^160-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt width]
  owalk 3
  refine rx_branchTo_succ (g := t_1e94_c38) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 2
  exact rx_ret

theorem boolArg (bit : x ≤ 1) (stack : S.length ≤ 40) :
    SFunc.RunExact prog s (St b (Nat.toB256 x :: tag :: S) M (G+40)) t_28a4_c119
      (.returned (St b S M G)) := by
  owalk 7
  refine rx_branchTo_succ (g := t_1e94_c38) ?_ rfl ?_
  · rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
  owalk 2
  exact rx_ret

theorem allocate (fp : mword M 64 = Nat.toB256 f) (lo : 96 ≤ M.size)
    (al : M.size%32=0) (hi : f ≤ 80000) (stack : S.length ≤ 40) :
    SFunc.RunExact prog s (St b (tag :: S) M (G+71)) t_2a30_c131
      (.returned (St b (Nat.toB256 f :: S) (M.write 64 (Nat.toB256 (f+192)).toBytes) G)) := by
  owalk 2
  refine rx_mloadN (i' := 64) rfl rfl al lo fp (by wroom) ?_
  owalk 12
  refine rx_bs ?_ ?_
  · onorm; split_ifs <;> first | omega | decide
  owalk 2
  onorm
  refine rx_mstoreN (i' := 64) (c := 3) rfl rfl
    (by rw [memExtSize_of_le al lo, Nat.sub_self]) rfl ?_
  ostep
  exact rx_ret

theorem endArg (limit : s.data.length < 2^64) :
    Nat.toB256 36 + (Nat.toB256 s.data.length - Nat.toB256 36) = Nat.toB256 s.data.length := by
  rw [sub_eq,add_eq,←toB256_mod (36 + _)]
  congr 1
  omega

end Blanc.Lift.FlatSafeOwner.Live.Catalog
