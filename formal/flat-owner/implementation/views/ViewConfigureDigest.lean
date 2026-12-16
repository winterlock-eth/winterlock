import FlatV.ViewDigestArgs
import FlatV.LiveDigest
import FlatV.ConfigDigest

/-! `configureDigest(signer, id, enable, deadline)` (route 215): the decoder
(entry 84), then entry 85: the body words at the free pointer, the body hash
and `_statement` (`body_fwd`, entry 165). -/
namespace Blanc.Lift.FlatSafeOwner.Views
open Jaune Blanc Blanc.Lift OwnerEvm Forward Live
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

def configureDigestSelector : Nat := 0xee13aa7a

/-- Entry 85 from any memory with the free pointer at `f`: the three body
words at `f + 32`, then entry 165. -/
theorem digestBody {dl zN f L : Nat} {en id : B256} (fork : CoveredFork s.benvStat.fork)
    (hz : zN < 2^128) (gh : GenesisHashes s b) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 1152 ≤ L) (hf : f + 4576 ≤ L) (lo : 128 ≤ f) (big : 96 ≤ M.size) (room : S.length ≤ 12)
    (gas : 40000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: en :: id :: Nat.toB256 zN :: tag :: S) M G) t_1054_c85
      (Ret1 L 40000 M S G) := by
  have push := fork.rules_push0
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  have hMb := hM
  have hM := hM'
  unfold t_1054_c85
  fpay 63
  fwalk 9
  rdfp
  fwalk 9
  wrt (f + 32)
  have s1 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 28
  fwalk 6
  wrt (f + 64)
  have s2 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 25
  fwalk 5
  wrt (f + 96)
  have s3 : Mw.size + 992 ≤ L := by omega
  clear top
  fpay 27
  fwalk 3
  refine Reaches.callRet (j := 165) (g := t_0a07_c165) rfl
    (body_fwd fork (by wv) (by decide) hz gh
      hLb wf fp al hL (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  have cm2 := calc_mono af2.cap
  try unfold t_0d3e_c85
  fpay 35
  fwalk 8
  exact Reaches.ret ⟨_, _, _, _, rfl, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `configureDigest` returns `_statement(Configure, signer, keccak(abi.encode(id,
enable, deadline)))`, assuming the bootstrap fact and the genesis stamp nonzero
(`GenesisHashes`, the `require`s of the signer row lookup). -/
theorem configureDigest (image : s.code = code) (fresh : Exec.FreshEntry s b)
    (fork : CoveredFork s.benvStat.fork) (value : s.value = 0)
    (lo : 132 ≤ s.data.length) (hi : s.data.length < 2^255)
    (sel : cdw s 0 / 2^224 = configureDigestSelector)
    (signer : cdw s 4 < 2^128) (enable : cdw s 68 < 2) (deadline : cdw s 100 < 2^64)
    (gh : GenesisHashes s b) (gas : 44000 ≤ b.gasLeft) :
    ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧
      post.output = toU8 (be 32 (Config.configDigestWord s b (cdw s 4) (cdw s 36) (cdw s 68) (cdw s 100))) ∧
      post.getStor = b.getStor ∧ ∀ o, Exec 0 s b o → o = .ok post := by
  refine readView (k := 215) (cost := 132) (f := t_03be_c215) image fresh fork value (by omega) (by omega)
    sel (by decide +kernel) rfl (by decide) (by omega) ?_
  have push := fork.rules_push0
  unfold t_03be_c215
  fpay 30
  cwalk 6
  try onorm
  refine Reaches.callRet (j := 84) (g := t_42bb_c84) rfl
    (configureArgs fork lo hi signer enable deadline (by simp) (by omega)) Args4.ret fun D q _ => ?_
  obtain ⟨b1, g1, e1, sb1, hg1⟩ := q
  cases e1
  obtain ⟨L, hL5120⟩ : ∃ L, L = 5120 := ⟨_, rfl⟩
  have wf : Mem.Wf startMem := startRoom.wf
  have fp : mword startMem 64 = Nat.toB256 128 := startRoom.free
  have al : startMem.size % 32 = 0 := by rw [startSize]
  have hLb : L ≤ 2^32 := by omega
  have hL : L % 32 = 0 := by omega
  have k1 : calculateMemoryGasCost L = 530 := by subst hL5120; decide
  have k96 : calculateMemoryGasCost startMem.size = 9 := by rw [startSize]; decide
  try unfold t_03cc_c215
  fpay 20
  fwalk 2
  refine Reaches.callRet (j := 85) (g := t_1054_c85) rfl
    (digestBody (L := L) fork signer (gh.state sb1) hLb wf fp al hL (by rw [startSize]; omega) (by omega)
      (by decide) (by rw [startSize]) (by simp) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := q
  cases e2
  obtain ⟨a2, m2', _, fe, sa2, eq2, room2, flo, fhi, _⟩ :=
    Config.digest (n := 0) fork ⟨wf, fp, by decide, by norm_num⟩ signer enable run
  have hx := (List.cons.inj (St.stack_inj eq2)).1
  have hm := St.memory_inj eq2
  subst hx hm
  have cap2 := af2.cap
  have gr2 := af2.grow
  rw [startSize] at gr2
  have cm2 := calc_mono cap2
  have fpm : mword m2 64 = Nat.toB256 fe := room2.free
  have fin : fe ≤ m2.size := by
    have := af2.fin
    rw [fpm, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at this
    exact this
  obtain ⟨K, hK⟩ : ∃ K, K = L + 32 := ⟨_, rfl⟩
  have kK : calculateMemoryGasCost K = 533 := by subst hK hL5120; decide
  rw [Config.configDigestWord_state sb1, ← toBytes_toB256]
  exact returnWord (L := K) rfl fork (by omega) room2.wf room2.free af2.al (by omega) (by omega) (by omega)
    room2.low (by omega) (by simp) (by omega)

end Blanc.Lift.FlatSafeOwner.Views
