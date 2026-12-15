import FlatV.RetireDecode
import OwnerEvm.Fwd

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem rx_slt {fs : List SFunc} {x y v : B256} {f : SFunc} {o : Outcome}
    (hv : B256.sltCheck x y = v) (room : S.length < 1024)
    (tail : SFunc.RunExact fs s (St b (v :: S) M G) f o) :
    SFunc.RunExact fs s (St b (x :: y :: S) M (G+3)) (.next (.reg .slt) f) o :=
  rx_binary (fn := B256.sltCheck) (c := gVerylow) (by rintro ⟨⟩) (fun _ => rfl) hv room tail

private theorem narrow {n bits : Nat} (bound : n < 2^bits) (hi : bits < 256) :
    (Nat.toB256 n &&& Nat.toB256 (2^bits-1)) = Nat.toB256 n := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
  rw [and_eq,Nat.mod_eq_of_lt (by omega : n < 2^256),
    Nat.mod_eq_of_lt (by omega : 2^bits-1 < 2^256),and_low_mask,Nat.mod_eq_of_lt bound]

theorem arg128 {off : Nat}
    (room : S.length ≤ 32) (lo : off < 2^256) (width : cdw s off < 2^128) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: tag :: S) M (G+52)) t_29dc_c116
      (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt lo]
  owalk 2
  refine rx_and (narrow width (by decide)) (by wroom) ?_
  owalk 3
  refine rx_branchTo_succ (g := t_0a57_c9) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 4
  exact rx_ret

theorem arg64 {off : Nat}
    (room : S.length ≤ 32) (lo : off < 2^256) (width : cdw s off < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 off :: tag :: S) M (G+52)) t_2ddb_c117
      (.returned (St b (Nat.toB256 (cdw s off) :: S) M G)) := by
  owalk 3
  rw [dataWord_eq,Nat.mod_eq_of_lt lo]
  owalk 2
  refine rx_and (narrow width (by decide)) (by wroom) ?_
  owalk 3
  refine rx_branchTo_succ (g := t_0a57_c9) (by simp [B256.eqCheck]; decide) rfl ?_
  owalk 4
  exact rx_ret

theorem readSlice {pos : Nat} (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 32) (fits : pos+32+cdw s pos ≤ s.data.length)
    (hi : s.data.length < 2^64) :
    SFunc.RunExact prog s (St b (Nat.toB256 pos :: Nat.toB256 s.data.length :: tag :: S)
      M (G+141)) t_2a1e_c118
      (.returned (St b (Nat.toB256 (cdw s pos) :: Nat.toB256 (pos+32) :: S) M G)) := by
  have push := fork.rules_push0
  owalk 7
  refine rx_slt (v := 1) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_left
    apply (B256.slt_iff (by rw [toNat_toB256']; omega)).mpr
    right
    change (Nat.toB256 pos + Nat.toB256 31).toNat < _
    rw [add_eq,toNat_toB256',toNat_toB256']
    omega
  ostep
  refine rx_bs (by decide) ?_
  owalk 4
  rw [dataWord_eq,Nat.mod_eq_of_lt (by omega : pos < 2^256)]
  owalk 5
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 15
  refine rx_bs ?_ ?_
  · onorm; omega
  owalk 6
  rw [show Bytes.toB256 [32] = Nat.toB256 32 from rfl,add_eq]
  exact rx_ret

theorem decode (fork : CoveredFork s.benvStat.fork)
    (room : S.length ≤ 20) (gas : 1000 ≤ G)
    (off : cdw s 68 = 128) (fits : 164 + cdw s 132 ≤ s.data.length)
    (hi : s.data.length < 2^64) (actor : cdw s 4 < 2^128)
    (group : cdw s 36 < 2^64) (sur : cdw s 100 < 2^128) :
    ∃ g, G ≤ g+1000 ∧ SFunc.RunExact prog s
      (St b (Nat.toB256 4 :: Nat.toB256 s.data.length :: tag :: S) M G) t_3042_c58
      (.returned (St b (Nat.toB256 (cdw s 100) :: proofLen s :: proofPtr s ::
        Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: S) M g)) := by
  let g := G-534
  have pay : G = g+534 := by unfold g; omega
  have push := fork.rules_push0
  refine ⟨g,by omega,?_⟩
  rw [pay]
  owalk 10
  refine rx_slt (v := 0) ?_ (by wroom) ?_
  · unfold B256.sltCheck
    apply ite_eq_right
    rw [B256.slt_iff (by decide),sub_eq,toNat_toB256']
    change ¬ (2^255 ≤ _ ∨ _ < 128)
    omega
  owalk 2
  refine rx_bs (by decide) ?_
  owalk 4
  refine rx_callRet rfl (arg128 (by wroom) (by decide) actor) ?_
  owalk 8
  refine rx_callRet rfl (arg64 (by wroom) (by decide) group) ?_
  owalk 7
  rw [show Sevm.dataWord s (Nat.toB256 4 + Bytes.toB256 [64]) = Nat.toB256 128 by
    change Sevm.dataWord s (Nat.toB256 68) = _
    rw [dataWord_eq,Nat.mod_eq_of_lt (by decide : 68 < 2^256),off]]
  owalk 5
  refine rx_bs (by decide) ?_
  owalk 7
  refine rx_callRet rfl (readSlice (pos := 132) fork (by wroom) fits hi) ?_
  owalk 13
  refine rx_callRet rfl (arg128 (by wroom) (by decide) sur) ?_
  owalk 11
  unfold proofLen proofPtr slicePos
  rw [off]
  exact rx_ret

end Blanc.Lift.FlatSafeOwner.Live
