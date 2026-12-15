import FlatV.CatalogBeginArg
import FlatV.UpdateCopyRest
import FlatV.ViewRead

namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

structure VoteArgs (s : Sevm) (m : Mem) : Prop where
  room : Room m 320 (1536+0)
  size : m.size = 320
  row : mword m 128 = Nat.toB256 (cdw s 4)
  account : mword m 160 = Nat.toB256 (cdw s 36)
  digest : mword m 192 = Nat.toB256 (cdw s 68)
  message : mword m 224 = Nat.toB256 (cdw s 100)
  nonce : mword m 256 = Nat.toB256 (cdw s 132)
  kind : mword m 288 = Nat.toB256 (cdw s 164)

theorem approvalArgs (fork : CoveredFork s.benvStat.fork) (len : S.length ≤ 4)
    (lo : 196 ≤ s.data.length) (hi : s.data.length < 2^255)
    (actor : cdw s 4 < 2^128) (account : cdw s 36 < 2^160)
    (flag : cdw s 100 ≤ 1) (kind : cdw s 164 < 2^8)
    (size : M.size = 96) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) :
    ∃ m, VoteArgs s m ∧
      SFunc.RunExact prog s (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M (G+549))
        t_2c1c_c82 (.returned (St b (Nat.toB256 128 :: S) m G)) := by
  have push := fork.rules_push0
  let x := (M.write 64 (Nat.toB256 320).toBytes).write 128 (Nat.toB256 (cdw s 4)).toBytes
  let y := (x.write 160 (Nat.toB256 (cdw s 36)).toBytes).write 192 (Nat.toB256 (cdw s 68)).toBytes
  let m := (y.write 224 (Nat.toB256 (cdw s 100)).toBytes).write 256 (Nat.toB256 (cdw s 132)).toBytes
  refine ⟨m.write 288 (Nat.toB256 (cdw s 164)).toBytes,?_,?_⟩
  swap
  · owalk 6
    refine rx_slt (v := 0) ?_ (by wroom) ?_
    · unfold B256.sltCheck
      apply ite_eq_right
      rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
      change ¬ (2^255 ≤ _ ∨ _ < 192)
      omega
    owalk 3
    refine rx_bs (by decide) ?_
    owalk 4
    refine rx_callRet rfl (Catalog.allocate fp (by omega) (by omega) (by decide) (by wroom)) ?_
    owalk 4
    refine rx_callRet rfl (Live.arg128 (by wroom) (by decide) actor) ?_
    owalk 2
    refine rx_mstoreN (i':=128) (n:=96) (c:=9) rfl
      (by rw [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 7
    rw [show Nat.toB256 4 + Bytes.toB256 [32] = Nat.toB256 36 from rfl,
      dataWord_eq,Nat.mod_eq_of_lt (by decide : 36 < 2^256)]
    refine rx_callRet rfl (Catalog.arg160 account (by wroom)) ?_
    owalk 4
    refine rx_mstoreN (i':=160) (n:=160) (c:=6) rfl
      (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 8
    rw [show Bytes.toB256 [64] + Nat.toB256 4 = Nat.toB256 68 from rfl,
      dataWord_eq,Nat.mod_eq_of_lt (by decide : 68 < 2^256)]
    refine rx_mstoreN (i':=192) (n:=192) (c:=6) rfl
      (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 7
    rw [show Nat.toB256 4 + Bytes.toB256 [96] = Nat.toB256 100 from rfl,
      dataWord_eq,Nat.mod_eq_of_lt (by decide : 100 < 2^256)]
    refine rx_callRet rfl (Catalog.boolArg flag (by wroom)) ?_
    owalk 4
    refine rx_mstoreN (i':=224) (n:=224) (c:=6) rfl
      (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 8
    rw [show Bytes.toB256 [128] + Nat.toB256 4 = Nat.toB256 132 from rfl,
      dataWord_eq,Nat.mod_eq_of_lt (by decide : 132 < 2^256)]
    refine rx_mstoreN (i':=256) (n:=256) (c:=6) rfl
      (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 5
    refine rx_callRet rfl (Update.arg8 (by wroom) (by decide) kind) ?_
    owalk 4
    refine rx_mstoreN (i':=288) (n:=288) (c:=6) rfl
      (by simp only [Mem.size_write_word_at,size]; decide) rfl rfl ?_
    owalk 5
    exact rx_ret
  dsimp only [m,y,x]
  refine ⟨⟨by mem_disch,?_,by decide,by decide⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · mem_simp
  · simp only [Mem.size_write_word_at,size]; decide
  all_goals unfold mword; mem_simp

end Blanc.Lift.FlatSafeOwner.Views
