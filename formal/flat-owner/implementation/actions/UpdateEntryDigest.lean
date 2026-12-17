import FlatV.UpdateEncoding
import FlatV.LiveDigest
import FlatV.LiveGenesis
import FlatV.EditDigest
import FlatV.UpdateHead

/-! `editDigest(signer, target, next, possession, deadline)` (entry 80 and its
join 17), forward: the target group's head (89), the body encoder (129) with
the calldata key encoder (197) and its field checks (181, 163, 182), the body
hash and `_statement` (128). The digest's value comes from edit's backward
lemma `Edit.edit_digest_bytes` on the constructed run. -/

namespace Blanc.Lift.FlatSafeOwner.Live.Update
open Jaune Blanc Blanc.Lift OwnerEvm Forward
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

set_option maxRecDepth 8192 in
/-- Join 17 of `editDigest`: the head of the target's group (89), the body
encoding (129), its hash and `_statement(op, signer, body)` (128). -/
theorem join17_fwd {op role dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (hop : op < 7)
    (fits : Edit.Fits s 68) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 12000 ≤ L) (hf : f + 12000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 19)
    (gas : 72000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 op :: Nat.toB256 4102 :: Nat.toB256 0 :: Nat.toB256 dl ::
      Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_0fd0_c17 (Ret1 L 72000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hM' : M.size ≤ L := by omega
  have hcm := calc_mono hM'
  have cK := calc_mono (show L - 6016 ≤ L by omega)
  have cJ := calc_mono (show L - 2048 ≤ L by omega)
  have m36 : (340282366920938463463374607431768211455 &&& cdw s 36) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 / 18446744073709551616 =
      cdw s 36 / 2^64 % 2^64 := by
    rw [mask128]
    omega
  have hg : cdw s 36 / 2^64 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  unfold t_0fd0_c17
  fpay 49
  fwalk 11
  try onorm
  try rw [m36]
  refine Reaches.callRet (j := 89) (g := t_0f90_c89) rfl
    (headPubAll_fwd (L := L - 6016) fork gh (by omega) wf fp al (by omega) (by omega) (by omega) lo fin
      (by slen) (by omega)) Ret1.ret fun D q run => ?_
  obtain ⟨b1, _, m1, g1, e1, af1, hg1⟩ := q
  cases e1
  obtain ⟨a1, _, _, hp, fe, sa1, eq1, hin, room1, flo, fhi, keep1⟩ :=
    headPubRun (n := 0) fork ⟨wf, fp, lo, by omega⟩ hg run
  have hx := (List.cons.inj (St.stack_inj eq1)).1
  subst hx
  have hm := St.memory_inj eq1
  subst hm
  have sb1 : b1.state = b.state := (St.state_inj eq1).trans sa1
  clear eq1 run m36 hg
  have fp : mword m1 64 = Nat.toB256 fe := room1.free
  have fin1 : fe ≤ m1.size := by
    have := af1.fin
    rw [fp, toNat_toB256', Nat.mod_eq_of_lt (by have := af1.cap; omega)] at this
    exact this
  have wf := room1.wf
  have al := af1.al
  have grow1 := af1.grow
  have cap1 := af1.cap
  have hM : m1.size ≤ L := by omega
  have hcm := calc_mono hM
  have hl := hin.lo
  have hh := hin.hi
  have gh := gh.state sb1
  try unfold t_0ff1_c17
  fpay 58
  fwalk 4
  rdfp
  fwalk 9
  try onorm
  refine Reaches.second_eq' (y := Nat.toB256 (fe + 32)) (by congr 1; omega) ?_
  refine Reaches.callRet (j := 129) (g := t_467b_c129) rfl
    (encodeBody_fwd (p := fe + 32) (j := hp) (L := L - 2048) fork fits (by omega) (by omega) (by omega) wf fp al
      (by omega) (Nat.le_trans cap1 (Nat.sub_le_sub_left (by decide) L)) (by omega) (by omega) (by omega) fin1
      (by slen) (by omega)) RetQ.ret
    fun D q run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, hsz2, af2, kp2, -, hg2⟩ := q
  cases e2
  subst hx2
  have hb := Edit.headWords_bounds (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
    (cdw s 36 / 2^64 % 2^64) (sto_lt _ _ _)
  rw [show fe + 32 = 32 + fe by omega] at run
  obtain ⟨m2', g2', eq2, -, -, -⟩ := Edit.digestEncoding (n := 0) ht hin.digest hin.epoch hin.writes hb.2.1 hb.2.2
    hh ⟨wf, fp, by omega, by omega⟩ run
  clear run
  have sb2 : b2.state = b1.state := St.state_inj eq2
  clear eq2
  have gh := gh.state sb2
  have fp : mword m2 64 = Nat.toB256 fe := (kp2 64 (by omega)).trans fp
  have wf := af2.wf
  have al := af2.al
  have cap2 := af2.cap
  have grow2 := af2.grow
  have hM : m2.size ≤ L := by omega
  have hcm := calc_mono hM
  try unfold t_0a07_c17
  fpay 35
  fwalk 2
  rdfp
  fwalk 6
  wrt (fe)
  have v0 : mword Mw fe = Nat.toB256 352 := vk.trans (by wv)
  have s1 : Mw.size ≤ L - 2048 := by omega
  clear top
  fpay 16
  fwalk 2
  wrfpt (fe + 384)
  have s2 : Mw.size ≤ L - 2048 := by omega
  clear top
  carry v0 fe
  fpay 336
  fwalk 1
  rd (fe)
  rw [v0]
  fwalk 3
  kc (fe + 32) 352 96
  fwalk 1
  refine Reaches.callRet (j := 128) (g := t_1d05_c128) rfl
    (statementWide_fwd fork (by rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)]; omega) hs gh hLb wf fp al hL
      (by omega) (by omega) (by omega) (by omega) (by slen) (by omega)) Ret1.ret fun D q _ => ?_
  obtain ⟨_, _, m3, g3, e3, af3, hg3⟩ := q
  cases e3
  have cm3 := calc_mono af3.cap
  try unfold t_1006_c17
  fpay 37
  fwalk 9
  exact Reaches.ret ⟨_, _, _, _, rfl, af3.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `editDigest(signer, target, next, role = possession, deadline)` (entry 80):
operation 1 (edit) for role 0, operation 2 (possession) for role 1. -/
theorem digest {role dl f L : Nat} (fork : CoveredFork s.benvStat.fork) (hrole : role ≤ 1)
    (fits : Edit.Fits s 68) (hs : cdw s 4 < 2^128) (ht : cdw s 36 < 2^128) (gh : GenesisHashes s b)
    (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size + 12000 ≤ L) (hf : f + 12000 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 19)
    (gas : 73000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 dl :: Nat.toB256 role :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) ::
      Nat.toB256 (cdw s 4) :: tag :: S) M G) t_0fbd_c80 (Ret1 L 73000 M S G) := by
  have push := fork.rules_push0
  have hcm := calc_mono (show M.size ≤ L by omega)
  unfold t_0fbd_c80
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun hz => ?_) (fun hn => ?_)
  · have r0 : role = 0 := by
      have e := congrArg B256.toNat hz
      rw [toNat_toB256', Nat.mod_eq_of_lt (by omega)] at e
      exact e
    subst r0
    try unfold t_0fc7_c80
    fpay 14
    fwalk 2
    refine Reaches.jump (g := t_0fd0_c17) rfl ?_
    try onorm
    exact Reaches.mono (join17_fwd (op := 1) fork (by decide) fits hs ht gh hLb wf fp al hL hM hf lo fin
      (by slen) (by omega)) fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)
  · have r1 : role = 1 := by
      have : role ≠ 0 := by
        rintro rfl
        exact hn rfl
      omega
    subst r1
    try unfold t_0fcd_c80
    fpay 4
    fwalk 2
    try onorm
    exact Reaches.mono (join17_fwd (op := 2) fork (by decide) fits hs ht gh hLb wf fp al hL hM hf lo fin
      (by slen) (by omega)) fun o h => Ret1.from h (by omega) (by omega) (by decide) (Nat.le_refl _)

end Blanc.Lift.FlatSafeOwner.Live.Update
