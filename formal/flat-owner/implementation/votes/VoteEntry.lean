import FlatV.VoteValidate
import FlatV.LiveEntry

/-! Both `isValidSignature` entries, forward: the ABI decoders (114, 110),
the bodies (115; 111 with the version gate 184, the copy 125 and the hash of
the 66 data bytes), `_validate` (126), the magic word and `RETURN`. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Vote
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The canonical bytes32 layout: the envelope at 100, its length at 68. -/
theorem layout32 (off : cdw s 36 = 64) : Sign.pos s = 100 ∧ Sign.size s = cdw s 68 := by
  unfold Sign.pos Sign.size Sign.slicePtr Sign.sliceLen Sign.sliceWord
  rw [off, toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt (cdw_lt _ _)]
  exact ⟨rfl, rfl⟩

/-- The canonical bytes layout: the 66 data bytes at 100, the envelope at 228. -/
theorem layout66 (first : cdw s 4 = 64) (off : cdw s 36 = 192) (plen : cdw s 68 = 66) :
    Sign.pos s = 228 ∧ Sign.size s = cdw s 196 ∧ Sign.sliceLen s 4 = Nat.toB256 66 ∧
      Sign.slicePtr s 4 = Nat.toB256 100 := by
  unfold Sign.pos Sign.size Sign.slicePtr Sign.sliceLen Sign.sliceWord
  rw [off, first, toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt (cdw_lt _ _)]
  refine ⟨rfl, rfl, ?_, rfl⟩
  rw [show (4 + 64) % 2^256 = 68 from rfl, plen]

/-- The copy's return: 194 on top, the 66 bytes at 128 inside memory, the
free pointer still 128, no gas gained. -/
abbrev RetCopy (L : Nat) (b : Devm) (M : Mem) (S : List B256) (G : Nat) (bs : Bytes) (o : Outcome) : Prop :=
  ∃ m g, o = .returned (St b (Nat.toB256 194 :: S) m g) ∧ After L M m ∧ mword m 64 = Nat.toB256 128 ∧
    226 ≤ m.size ∧ (m.read 128 66).1 = bs ∧ G + calculateMemoryGasCost M.size ≤ g + calculateMemoryGasCost m.size + 600 ∧ g ≤ G

theorem RetCopy.ret {L : Nat} {b : Devm} {M : Mem} {S : List B256} {G : Nat} {bs : Bytes} (o : Outcome)
    (h : RetCopy L b M S G bs o) : ∃ D, o = .returned D := let ⟨_, _, e, _⟩ := h; ⟨_, e⟩

/-- `abi.encodePacked(data)` for the 66 data bytes (entry 125) at 128: the
copy and a zero word after it; returns the end 194. -/
theorem copy125_fwd {L : Nat} {pt : B256} (fork : CoveredFork s.benvStat.fork) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (h256 : 256 ≤ L) (room : S.length ≤ 1000)
    (gas : 600 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 128 :: Nat.toB256 66 :: pt :: tag :: S) M G) t_4501_c125
      (RetCopy L b M S G (s.data.sliceD pt.toNat 66 0)) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have c3 : ceilDiv 66 32 = 3 := by decide
  unfold t_4501_c125
  fpay 20
  fwalk 4
  refine Reaches.cdcopyP (d' := 128) (n' := 66) (L := L) (by vnum) (by vnum) al hL hM (by omega) (by omega) ?_
  clear al hcm hM
  intro Mc gc al growc hM topc potc hcm wfc kkc eqc
  have fp := (kkc wf 64 (by omega)).trans fp
  have rc : (Mc.read 128 66).1 = s.data.sliceD pt.toNat 66 0 := by
    rw [eqc]
    exact read_write_self wf (by rw [sliceD_length])
  have gc0 := calc_mono growc
  have wf := wfc wf
  clear wfc kkc eqc
  fpay 24
  fwalk 5
  wrb (194)
  have rw' := (kb 128 66 (Or.inl (by omega))).trans rc
  have gw0 := calc_mono grow
  fpay 26
  fwalk 3
  refine Reaches.second_eq' (y := Nat.toB256 194) (by vlit) ?_
  exact Reaches.ret ⟨_, _, rfl, After.of wf al (by omega) fp (by omega) (by omega) hM hLb, fp, by omega, rw',
    by omega, by omega⟩

/-- Body 115 (`isValidSignature(bytes32,bytes)`): `_validate(digest, envelope)`,
then the selector word. -/
theorem body115_fwd {b0 : Devm} (ok : Voting s b0)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b0)
    (fork : CoveredFork s.benvStat.fork) (st : b.getStor = b0.getStor) (kept : Sign.CodeKept b0 b)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (small : M.size ≤ 1024) (room : S.length ≤ 2)
    (gas : 3851000 + calculateMemoryGasCost 49152 ≤ G + calculateMemoryGasCost M.size) (bound : G < 2^256) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 (Sign.asked s) ::
      tag :: S) M G) t_042e_c115 (Ret1 49152 3851000 M S G) := by
  have push := fork.rules_push0
  have cm := calc_mono (show M.size ≤ 49152 by omega)
  unfold t_042e_c115
  fpay 36
  fwalk 7
  refine Reaches.callRet (j := 126) (g := t_149c_c126) rfl
    (validate ok tx fork st kept wf fp al big small (by slen) (by omega) (by omega)) ValRet.ret fun D r _ => ?_
  obtain ⟨b1, m1, g1, e1, -, -, af1, hg1⟩ := r
  cases e1
  have cm1 := calc_mono af1.cap
  try unfold t_043a_c115
  fpay 45
  fwalk 6
  try unfold t_0460_c3
  fwalk 6
  exact Reaches.ret ⟨_, _, _, _, rfl, af1, by omega⟩

/-- Stack room when the stack below is empty or short. -/
macro "elen" : tactic => `(tactic| first | slen | simp)

set_option hygiene false in
/-- The gate's flag test: `iszero(iszero(v))` of a nonzero `v` is not zero. -/
macro "gbad" : tactic => `(tactic| (
  exfalso
  first
  | exact hv (eqCheck_ne_zero (eqCheck_eq_zero h))
  | (onorm at h; exact hv (eqCheck_ne_zero (eqCheck_eq_zero h)))
  | (simp only [B256.eqCheck] at h; split_ifs at h <;> simp_all)))

/-- Body 111 (`isValidSignature(bytes,bytes)`): exactly 66 data bytes, the
version gate, the hash of the 66 bytes, `_validate`, then the selector word. -/
theorem body111_fwd {b0 : Devm} {pt : B256} (ok : Voting s b0)
    (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b0) (ver : VersionAnswer s b)
    (fork : CoveredFork s.benvStat.fork) (st : b.getStor = b0.getStor) (kept : Sign.CodeKept b0 b)
    (hk : kec (s.data.sliceD pt.toNat 66 0) = Sign.asked s)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 128) (al : M.size % 32 = 0) (big : 96 ≤ M.size)
    (small : M.size ≤ 128) (room : S.length ≤ 1)
    (gas : 3975000 ≤ G) (bound : G < 2^256) :
    Reaches prog s (St b (Nat.toB256 (Sign.size s) :: Nat.toB256 (Sign.pos s) :: Nat.toB256 66 :: pt ::
      tag :: S) M G) t_08e4_c111 (Ret1 49152 3975000 M S G) := by
  have push := fork.rules_push0
  have c49 : calculateMemoryGasCost 49152 = 9216 := by decide
  unfold t_08e4_c111
  fpay 41
  fwalk 8
  refine Reaches.branchTo_cases (g := t_08fa_c9) rfl (fun _ => ?_) (fun h => ?_)
  rotate_left
  · vlitbad
  try unfold t_08f0_c111
  fpay 26
  fwalk 3
  refine Reaches.callRet (j := 184) (g := t_1c7b_c184) rfl
    (gate fork ver wf fp al big small (by slen) (by omega) (by omega)) RetGate.ret fun D r _ => ?_
  obtain ⟨b1, v1, m1, g1, e1, hv, st1, kept1, af1, fp1, hg1, le1⟩ := r
  cases e1
  have cmg := calc_mono af1.cap
  have c224 : calculateMemoryGasCost 224 = 21 := by decide
  try unfold t_08f8_c111
  fpay 31
  fwalk 2
  try unfold t_08fa_c9
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · gbad
  try unfold t_0931_c9
  obtain ⟨L, eL⟩ : ∃ L, L = 256 := ⟨_, rfl⟩
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have cap1 := af1.cap
  have gr1 := af1.grow
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have cL : calculateMemoryGasCost L ≤ 24 := by rw [eL]; decide
  clear wf al fp
  have wf := af1.wf
  have al := af1.al
  have fp := fp1
  fpay 49
  fwalk 5
  rdfp
  fwalk 5
  refine Reaches.callRet (j := 125) (g := t_4501_c125) rfl
    (copy125_fwd (L := L) fork hLb wf fp al hL hM (by omega) (by slen) (by omega)) RetCopy.ret fun D r _ => ?_
  obtain ⟨m2, g2, e2, af2, fp2, big2, rc, hg2, le2⟩ := r
  cases e2
  clear wf al fp hM hcm
  have wf := af2.wf
  have al := af2.al
  have fp := fp2
  have hM := af2.cap
  have gr2 := af2.grow
  have hcm := calc_mono hM
  try unfold t_0944_c9
  fpay 346
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.second_eq' (y := Nat.toB256 66) (by vlit) ?_
  kc 128 66 48
  rw [rc, show Bytes.keccak (s.data.sliceD pt.toNat 66 0) = Nat.toB256 (Sign.asked s) by
    rw [← hk]
    exact (toB256_toNat _).symm]
  fwalk 3
  refine Reaches.callRet (j := 126) (g := t_149c_c126) rfl
    (validate ok tx fork (st1.trans st) (Sign.CodeKept.trans kept kept1) wf fp al (by omega) (by omega)
      (by slen) (by omega) (by omega)) ValRet.ret fun D r _ => ?_
  obtain ⟨b3, m3, g3, e3, -, -, af3, hg3⟩ := r
  cases e3
  have cm3 := calc_mono af3.cap
  try unfold t_0953_c9
  fpay 47
  fwalk 6
  try unfold t_0979_c10
  fwalk 7
  exact Reaches.ret ⟨_, _, _, _, rfl, af3.trans (by omega) le_rfl, by omega⟩

/-- The magic word at the free pointer and `RETURN` (join 81); the code of
entry 234's tail is the same. -/
theorem magic_fwd {w : B256} {La : Nat} {M0 : Mem} (fork : CoveredFork s.benvStat.fork) (af : After La M0 M)
    (hLa : La ≤ 49152) (room : S.length ≤ 4)
    (gas : 9500 ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (w :: S) M G) t_01ed_c237 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  obtain ⟨f, hf⟩ : ∃ f, (mword M 64).toNat = f := ⟨_, rfl⟩
  have fp : mword M 64 = Nat.toB256 f := by rw [← hf]; exact af.fp
  have lo : 128 ≤ f := hf ▸ af.lo
  have fin : f ≤ M.size := hf ▸ af.fin
  have cap := af.cap
  have wf := af.wf
  have al := af.al
  obtain ⟨L, eL⟩ : ∃ L, L = 49184 := ⟨_, rfl⟩
  have hL : L % 32 = 0 := by omega
  have hLb : L ≤ 2^32 := by omega
  have hM : M.size ≤ L := by omega
  have hcm := calc_mono hM
  have cL : calculateMemoryGasCost L ≤ 9300 := by rw [eL]; decide
  clear af hf
  unfold t_01ed_c237
  fpay 32
  fwalk 2
  rdfp
  fwalk 5
  wr (f)
  fpay 46
  fwalk 3
  refine Reaches.jump (g := t_01bb_c81) rfl ?_
  unfold t_01bb_c81
  fwalk 2
  rdfp
  fwalk 4
  refine Reaches.second_eq' (y := Nat.toB256 32) (by vlit) ?_
  have e1 : (Nat.toB256 f).toNat = f := by vnum
  have e2 : (Nat.toB256 32).toNat = 32 := by vnum
  exact ⟨_, ⟨_, rfl⟩, rx_return (by rw [St.extCost_eq rfl, e1, e2, memExtSize_of_le al (by omega), Nat.sub_self])
    rfl⟩

/-- Entry 237 (`isValidSignature(bytes32,bytes)`) from the selected entry. -/
theorem entry237_fwd (ok : Voting s b) (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b)
    (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = 0x1626ba7e) (off : cdw s 36 = 64)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (gas : 3880000 ≤ G) (bound : G < 2^256) :
    Reaches prog s (St b [Nat.toB256 0x1626ba7e] startMem G) t_01da_c237 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have hsz := startSize
  obtain ⟨pz, sz⟩ := layout32 off
  have hs := ok.split.size
  have c49 : calculateMemoryGasCost 49152 = 9216 := by decide
  unfold t_01da_c237
  fpay 33
  cwalk 6
  refine Reaches.callRet (j := 114) (g := t_3cb4_c114) rfl
    (unpack32 hi off (by omega) (by omega) fork (by elen) (by omega)) LeafSB.ret fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := Sign.digest_args run
  have hX := St.stack_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear eq1 run
  rw [hX]
  clear hX
  rw [show Sign.sliceLen s 36 = Nat.toB256 (Sign.size s) from (toB256_toNat _).symm,
    show Sign.slicePtr s 36 = Nat.toB256 (Sign.pos s) from (toB256_toNat _).symm,
    show cdw s 4 = Sign.asked s by unfold Sign.asked; rw [ite_eq_left sel]]
  try unfold t_01e8_c237
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 115) (g := t_042e_c115) rfl
    (body115_fwd ok tx fork (stor_eq_of_state sb1) (fun x _ => code_eq_of_state sb1 x) startRoom.wf
      startRoom.free (by omega) (by omega) (by omega) (by elen) (by omega) (by omega)) Ret1.ret fun D r _ => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  exact magic_fwd fork af2 le_rfl (by elen) (by omega)

/-- Entry 234 (`isValidSignature(bytes,bytes)`) from the selected entry. -/
theorem entry234_fwd (ok : Voting s b) (tx : Sign.kind s ≠ 2 → Sign.nonce s + 1 < 2^256 ∧ NonceAnswer s b)
    (ver : VersionAnswer s b) (fork : CoveredFork s.benvStat.fork) (sel : cdw s 0 / 2^224 = 0x20c13b0b)
    (first : cdw s 4 = 64) (off : cdw s 36 = 192) (plen : cdw s 68 = 66)
    (hi : s.data.length < 2^64) (span : Sign.pos s + Sign.size s ≤ s.data.length)
    (gas : 3990000 ≤ G) (bound : G < 2^256) :
    Reaches prog s (St b [Nat.toB256 0x20c13b0b] startMem G) t_0246_c234 (fun o => ∃ D, o = .halted D) := by
  have push := fork.rules_push0
  have hsz := startSize
  obtain ⟨pz, sz, l4, -⟩ := layout66 first off plen
  have nsel : ¬ (cdw s 0 / 2^224 = 0x1626ba7e) := by rw [sel]; decide
  have hs := ok.split.size
  unfold t_0246_c234
  fpay 33
  cwalk 6
  refine Reaches.callRet (j := 110) (g := t_3e5f_c110) rfl
    (unpack66 hi first off plen (by omega) (by omega) fork (by elen) (by omega)) LeafSB.ret fun D r run => ?_
  obtain ⟨b1, X1, g1, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨g1', eq1, -⟩ := Sign.legacy_args run
  have hX := St.stack_inj eq1
  have sb1 : b1.state = b.state := St.state_inj eq1
  clear eq1 run
  rw [hX]
  clear hX
  rw [show Sign.sliceLen s 36 = Nat.toB256 (Sign.size s) from (toB256_toNat _).symm,
    show Sign.slicePtr s 36 = Nat.toB256 (Sign.pos s) from (toB256_toNat _).symm, l4]
  try unfold t_0254_c234
  fpay 22
  fwalk 2
  refine Reaches.callRet (j := 111) (g := t_08e4_c111) rfl
    (body111_fwd (pt := Sign.slicePtr s 4) ok tx (ver.same sb1) fork (stor_eq_of_state sb1)
      (fun x _ => code_eq_of_state sb1 x)
      (by unfold Sign.asked; rw [ite_eq_right nsel])
      startRoom.wf startRoom.free (by omega) (by omega) (by omega) (by elen) (by omega) (by omega)) Ret1.ret
    fun D r _ => ?_
  obtain ⟨b2, x2, m2, g2, e2, af2, hg2⟩ := r
  cases e2
  have cm2 := calc_mono af2.cap
  have c49 : calculateMemoryGasCost 49152 = 9216 := by decide
  exact magic_fwd fork af2 le_rfl (by elen) (by omega)

end Blanc.Lift.FlatSafeOwner.Live.Vote
