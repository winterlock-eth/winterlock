import FlatV.ViewFlags

/-! `retired(id)`: byte 8 of the status word. -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {s : Sevm} {b : Devm}

def retiredSelector : Nat := 0xa7e5b751

/-- Byte 8 of a storage word, as the compiled `uint8(w >> 64)` computes it. -/
theorem statusByte (W : Nat) (hW : W < 2^256) :
    Bytes.toB256 [0xff] &&& (Nat.toB256 W / Bytes.toB256 [0x01, 0, 0, 0, 0, 0, 0, 0, 0]) =
      Nat.toB256 (W / 2^64 % 256) := by
  have h1 : Bytes.toNat [0x01, 0, 0, 0, 0, 0, 0, 0, 0] = 2^64 := by decide
  have h2 : Bytes.toNat [0xff] = 255 := by decide
  rw [lit_eq [0x01, 0, 0, 0, 0, 0, 0, 0, 0] (by decide), lit_eq [0xff] (by decide), h1, h2,
    div_eq _ _ (by norm_num), and_eq, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (show 2^64 < 2^256 by norm_num),
    Nat.mod_eq_of_lt (show 255 < 2^256 by norm_num),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hW), mask8]

/-- The status word of profile `id` is mapping 5; `retired` is its byte 8. -/
theorem retired (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 36 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = retiredSelector) (gas : 3100 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = boolWord (sto b s.currentTarget (mapSlot (cdw s 4) 5) / 2^64 % 256) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 219) (cost := 133) (f := t_035a_c219) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_035a_c219
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 82) (g := t_4016_c82) rfl (decodeWord fork lo hi (by simp) (by omega))
    Arg.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL256⟩ : ∃ L, L = 256 := ⟨_, rfl⟩
  obtain ⟨wf, fp, al, hLb, hL, hM, k256, k96, sz⟩ := startFacts hL256
  have hcm := calc_mono hM
  unfold t_0368_c219
  fpay 20
  fwalk 4
  wr (0)
  have v0 := vk
  fpay 20
  fwalk 2
  wr (32)
  carry v0 (0)
  have v5 : FlatSafeOwner.mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 60
  fwalk 2
  kc (0) 64 42
  have hh : Bytes.keccak (Mw.read 0 64).1 = Nat.toB256 (mapSlot (cdw s 4) 5) := by
    rw [read_words2, v0, show 0 + 32 = 32 from rfl, v5, toBytes_toB256, toBytes_toB256, ← toU8_append]
    unfold mapSlot Hk
    exact (toB256_toNat _).symm
  rw [hh]
  sl
  rw [getStorVal_eq_sto, sto_state sb1]
  fpay 40
  fwalk 6
  have wl : sto b s.currentTarget (mapSlot (cdw s 4) 5) < 2^256 := B256.toNat_lt _
  refine Reaches.jump (g := t_0388_c91) rfl ?_
  rw [statusByte _ wl]
  exact returnBool rfl rfl fork hLb (by omega) wf fp al hL hM (by omega) (by decide) (by omega) (by simp)
    (by omega)

end Blanc.Lift.FlatSafeOwner.Views
