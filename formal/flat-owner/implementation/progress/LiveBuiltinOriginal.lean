import FlatV.LiveVerify
import FlatV.BuiltinOriginal

/-! The built-in original leanSPHINCS path (code 2) of `Profiles.checkBuiltin` (entry 141)
and of `_verify` (entry 122): the built-in profile is laid out (186), the pinned verifier's
code hash is checked, the index and height are 0, the proof has 5,684 bytes, the arguments
`verify(key << 128, key & ~(2^128-1), digest, proof)` are ABI-encoded (156) behind the
selector 0x2bf6eda8, and `_ask` (155, `exact` false) makes the one STATICCALL to the pinned
verifier with the fixed 3,000,000 stipend. The verifier's answer is the premise `Accepts`
(one true word): the non-exact test of `_ask` also accepts longer answers, so this premise
is stronger than the contract needs. The code hash is a premise. -/

namespace Blanc.Lift.Forward
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
variable {fs : List SFunc} {s : Sevm} {b : Devm} {M : Mem} {S : List B256}
  {f : SFunc} {G : Nat} {P : Outcome → Prop}

/-- `MSTORE` below the cap that names the written memory. -/
theorem Reaches.mstoreE {i v : B256} {i' L : Nat} (hi : i.toNat = i') (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hin : i' + 32 ≤ L)
    (gas : 3 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size)
    (k : ∀ (M' : Mem) (g : Nat), M'.size % 32 = 0 → M.size ≤ M'.size → i' + 32 ≤ M'.size → M'.size ≤ L →
      g + calculateMemoryGasCost M'.size + 3 = G + calculateMemoryGasCost M.size →
      calculateMemoryGasCost M'.size ≤ calculateMemoryGasCost L → M' = M.write i' v.toBytes →
      Reaches fs s (St b S M' g) f P) :
    Reaches fs s (St b (i :: v :: S) M G) (.next (.reg .mstore) f) P := by
  have cap := memExt_cap (sz := 32) (i := i') al hL hM hin
  have ge := memExt_ge (n := M.size) (i := i') al (by decide : 0 < 32)
  have le := memExtSize_le al i' 32
  have cm := calc_mono cap
  have cm0 := calc_mono le
  have sz : (M.write i' v.toBytes).size = memExtSize M.size i' 32 :=
    Mem.size_write_of_size rfl al (B256.length_toBytes v)
  refine Reaches.pay (3 + (calculateMemoryGasCost (memExtSize M.size i' 32) - calculateMemoryGasCost M.size))
    (by omega) fun g eq => ?_
  refine Reaches.back (fun _ r => rx_mstoreN hi rfl rfl rfl r)
    (k _ g ?_ ?_ ?_ ?_ ?_ ?_ rfl)
  · rw [sz]; exact memExtSize_32 al _ _
  · rw [sz]; exact le
  · rw [sz]; exact ge
  · rw [sz]; exact cap
  · rw [sz]; omega
  · rw [sz]; exact cm

end Blanc.Lift.Forward

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `Profiles._ask(verifier, data, 1, false)` (entry 155) when the verifier answers
one true word on the `bytes` at `q`. -/
theorem askLoose155_fwd {q n : Nat} {ver : B256} {input : Bytes} (fork : CoveredFork s.benvStat.fork)
    (ok : Accepts s b ver.toAdr input) (wf : Mem.Wf M) (al : M.size % 32 = 0) (hMb : M.size ≤ 2^32)
    (lo : 96 ≤ q) (hq : mword M q = Nat.toB256 n) (hin : q + 32 + n ≤ M.size)
    (inp : (M.read (q + 32) n).1 = input) (room : S.length ≤ 140) (gas : 3110000 ≤ G) :
    Reaches prog s (St b (Nat.toB256 0 :: Nat.toB256 1 :: Nat.toB256 q :: ver :: tag :: S) M G) t_3c21_c155
      (ScrW M S G 3010000 1) := by
  have push := fork.rules_push0
  unfold t_3c21_c155
  fpay 39
  fwalk 5
  rd (q)
  rw [hq]
  fwalk 5
  refine Reaches.staticcallN (i := q + 32) (n := n) fork ok.depth (by wroom)
    (by rfl) (by onorm)
    (by onorm) (by rfl)
    (by rfl) al hin (by omega) ok.plain ok.regular
    (by rw [inp]; exact ok.answer) (by omega) fun d hrd cost => ?_
  have hl : ((toU8 (be 32 1)).take 32).length = 32 := by decide
  have size : ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)).size = M.size := by
    refine (Mem.size_write_of_size (len := 32) ?_ al hl).trans (memExtSize_of_le al (by omega))
    exact memExtsSize_two (j := 0) (t := 32) al hin (by omega)
  have m0 : mword ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) 0 = 1 := by
    unfold mword
    rw [List.take_of_length_le (by decide)]
    mem_simp
    rfl
  have sc : Scratch M ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) := by
    refine ⟨by mem_disch, fun j hj => ?_⟩
    unfold mword
    rw [List.take_of_length_le (by decide)]
    mem_simp
  generalize ((M.extends [(q + 32, n), (0, 32)]).write 0 ((toU8 (be 32 1)).take 32)) = m' at size m0 sc ⊢
  have al' : m'.size % 32 = 0 := by rw [size]; exact al
  clear al
  have al := al'
  fpay 93
  fwalk 13
  rd (0)
  rw [m0]
  fwalk 14
  rw [hrd]
  refine Reaches.second_eq' (y := 1) (by decide) ?_
  exact Reaches.ret ⟨_, _, _, rfl, size, sc, by omega⟩

/-- `abi.encode(w0, w1, digest, proof)` (entry 156) at `q`: four head words, then the
proof bytes at `q + 128` (entry 204). -/
theorem original156_fwd {w0 w1 dg ptr : B256} {q n f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hn : n ≤ 32768) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + n + 192 ≤ L) (hq96 : 96 ≤ q) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 4500 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 q :: Nat.toB256 n :: ptr :: dg :: w1 :: w0 :: tag :: S) M G)
      t_4be4_c156 (RetP L 4500 M S G (bytesTop (q + 128) n) f) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4be4_c156
  fpay 10
  fwalk 3
  wr (q)
  fpay 20
  fwalk 4
  wr (q + 32)
  fpay 20
  fwalk 4
  wr (q + 64)
  fpay 20
  fwalk 4
  wr (q + 96)
  fpay 40
  fwalk 8
  refine Reaches.callRet (j := 204) (g := t_4b15_c204) rfl
    (bytes_fwd (q := q + 128) fork (by wv) hn hLb wf fp al hL hM (by omega) (by omega) lo (by omega)
      (by slen) (by omega)) RetP.ret fun D r _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx, top2, fp2, af2, hg2⟩ := r
  cases e2
  subst hx
  have cm2 := calc_mono af2.cap
  try unfold t_3060_c62
  fpay 30
  fwalk 10
  exact Reaches.ret ⟨_, _, _, _, rfl, rfl, top2, fp2, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- The five head words and the proof bytes that entry 156 lays down at `q`. -/
theorem original_read {m : Mem} {q : Nat} {ptr dg w0 w1 : B256} (wf : Mem.Wf m) (hq : q + 5900 < 2^256) :
    ((originalImage s m (Nat.toB256 q) w0 w1 dg ptr (Nat.toB256 5684)).read q 5856).1 =
      w0.toBytes ++ (w1.toBytes ++ (dg.toBytes ++ ((Nat.toB256 128).toBytes ++ ((Nat.toB256 5684).toBytes ++
        (s.data.sliceD ptr.toNat 5684 0 ++ List.replicate 12 0))))) := by
  unfold originalImage bytesImage
  have a0 : (Nat.toB256 q).toNat = q := by onorm
  have a1 : (Nat.toB256 q + Nat.toB256 32).toNat = q + 32 := by onorm
  have a2 : (Nat.toB256 q + Nat.toB256 64).toNat = q + 64 := by onorm
  have a3 : (Nat.toB256 q + Nat.toB256 96).toNat = q + 96 := by onorm
  have a4 : (Nat.toB256 q + Nat.toB256 128).toNat = q + 128 := by onorm
  have a5 : (Nat.toB256 q + Nat.toB256 128 + Nat.toB256 32).toNat = q + 128 + 32 := by onorm
  have a6 : (Nat.toB256 q + Nat.toB256 128 + Nat.toB256 5684 + Nat.toB256 32).toNat = q + 128 + 5684 + 32 := by
    onorm
  have a7 : (Nat.toB256 5684).toNat = 5684 := by onorm
  rw [a0, a1, a2, a3, a4, a5, a6, a7, read_original]
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _)]
  have c128 : toU8 (be 32 128) = (Nat.toB256 128).toBytes := by rfl
  have c5684 : toU8 (be 32 5684) = (Nat.toB256 5684).toBytes := by rfl
  have c0 : List.sliceD (Nat.toB256 0).toBytes 0 12 0 = List.replicate 12 (0 : UInt8) := by rfl
  rw [c128, c5684, c0]

/-- Entry 156 writes nothing below `q`. -/
theorem original_below {m : Mem} {q j : Nat} {ptr dg w0 w1 : B256} (wf : Mem.Wf m) (hq : q + 5900 < 2^256)
    (hj : j + 32 ≤ q) :
    mword (originalImage s m (Nat.toB256 q) w0 w1 dg ptr (Nat.toB256 5684)) j = mword m j := by
  unfold originalImage bytesImage mword
  have a0 : (Nat.toB256 q).toNat = q := by onorm
  have a1 : (Nat.toB256 q + Nat.toB256 32).toNat = q + 32 := by onorm
  have a2 : (Nat.toB256 q + Nat.toB256 64).toNat = q + 64 := by onorm
  have a3 : (Nat.toB256 q + Nat.toB256 96).toNat = q + 96 := by onorm
  have a4 : (Nat.toB256 q + Nat.toB256 128).toNat = q + 128 := by onorm
  have a5 : (Nat.toB256 q + Nat.toB256 128 + Nat.toB256 32).toNat = q + 128 + 32 := by onorm
  have a6 : (Nat.toB256 q + Nat.toB256 128 + Nat.toB256 5684 + Nat.toB256 32).toNat = q + 128 + 5684 + 32 := by
    onorm
  have a7 : (Nat.toB256 5684).toNat = 5684 := by onorm
  rw [a0, a1, a2, a3, a4, a5, a6, a7]
  mem_simp

set_option maxRecDepth 8192 in
/-- Code 2 of `checkBuiltin` from the return of entry 156 (block 31b5): the length
word and the free pointer are written, the selector is merged into the word before
the arguments, and `_ask(dependency, data, 1, false)` (155) returns one true word. -/
theorem tail141o_fwd {f L : Nat} {input : Bytes} {z1 z2 n0 pt z3 z4 dg key two : B256}
    (fork : CoveredFork s.benvStat.fork)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 2).dependency).toAdr input)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 (f + 576)) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 6656 ≤ L) (fin : f + 6468 ≤ M.size) (lo : 128 ≤ f)
    (dep : mword M (f + 384 + 64) = Nat.toB256 (builtinProfile 2).dependency)
    (inp : toU8 (be 4 0x2bf6eda8) ++ (M.read (f + 576 + 36) 5856).1 = input) (room : S.length ≤ 70)
    (gas : 3120000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (f + 6468) :: z1 :: Nat.toB256 (f + 384) :: z2 :: n0 :: pt :: z3 :: z4 ::
      dg :: key :: two :: tag :: S) M G) t_31b5_c66 (RetW L 3020000 M S G 1) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_31b5_c66
  fpay 60
  fwalk 3
  rdfp
  fwalk 6
  wrb (f + 576)
  have len5 : mword Mw (f + 576) = Nat.toB256 5860 := by
    rw [vk]
    onorm; apply B256.toNat_inj; rw [toNat_toB256', toNat_toB256']; omega
  have img1 := kb (f + 576 + 36) 5856 (by omega)
  have dep1 := (kk (f + 384 + 64) (by omega)).trans dep
  fpay 16
  swalk 2
  wrfpb (f + 6468)
  carry len5 (f + 576)
  carry dep1 (f + 384 + 64)
  have img2 := (kb (f + 576 + 36) 5856 (by omega)).trans img1
  fpay 40
  fwalk 4
  rd (f + 576 + 32)
  fwalk 5
  simp only [List.set, Fin.isValue]
  refine Reaches.second_eq' (y := selWord 0x2bf6eda8 (Mw.read (f + 576 + 32) 32).1)
    (by
      unfold selWord mword
      refine congrArg₂ _ (by rfl) (congrArg₂ _ (by rfl) rfl)) ?_
  refine Reaches.mstoreE (i' := f + 576 + 32) (L := L) (by onorm) al hL hM
    (by omega) (by omega) fun M' g al' grow' inn' hM' pot' hcm' eqM => ?_
  have wf' : Mem.Wf M' := by rw [eqM]; mem_disch
  have len6 : mword M' (f + 576) = Nat.toB256 5860 := by
    rw [← len5]
    unfold mword
    rw [eqM, read_write_disj wf (Or.inl (by omega))]
  have dep6 : mword M' (f + 384 + 64) = Nat.toB256 (builtinProfile 2).dependency := by
    rw [← dep1]
    unfold mword
    rw [eqM, read_write_disj wf (Or.inl (by omega))]
  have fp6 : mword M' 64 = Nat.toB256 (f + 6468) := by
    rw [← fp]
    unfold mword
    rw [eqM, read_write_disj wf (Or.inl (by omega))]
  have inp6 : (M'.read (f + 576 + 32) 5860).1 = input := by
    rw [eqM, show 5860 = 32 + 5828 from rfl,
      selWord_read (sel := 0x2bf6eda8) (by decide) (by decide) wf (f + 576 + 32) 5828,
      show f + 576 + 32 + 4 = f + 576 + 36 by omega, show 28 + 5828 = 5856 from rfl, img2]
    exact inp
  clear eqM
  have wf := wf'
  have al := al'
  have hM := hM'
  fpay 60
  swalk 2
  rd (f + 384 + 64)
  rw [dep6]
  swalk 9
  refine Reaches.callRet (j := 155) (g := t_3c21_c155) rfl
    (askLoose155_fwd (q := f + 576) (n := 5860) fork ok wf' al' (by omega) (by omega) len6 (by omega) inp6
      (by slen) (by omega)) ScrW.ret fun D r _ => ?_
  obtain ⟨b5, m5, g5, e5, sz5, sc5, hg5⟩ := r
  cases e5
  have cm5 := congrArg calculateMemoryGasCost sz5
  try unfold t_323e_c66
  fpay 60
  swalk 6
  refine Reaches.jump (g := t_3060_c62) rfl ?_
  try unfold t_3060_c62
  swalk 10
  exact Reaches.ret ⟨_, _, _, rfl, After.of sc5.wf (by rw [sz5]; exact al') (by omega)
    ((sc5.same 64 (Nat.le_refl _)).trans fp6) (by omega) (by omega) (by omega) hLb, by omega⟩

/-- `Profiles.checkBuiltin` (entry 141) for code 2 (original leanSPHINCS): the pinned
verifier has its pinned code hash, the index and height are 0, the proof has 5,684 bytes,
and the verifier answers one true word on the ABI call `originalInput`. -/
theorem builtin141o_fwd {f L : Nat} {ptr dg key : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hash : extHash b (Nat.toB256 (builtinProfile 2).dependency).toAdr =
      Nat.toB256 (builtinProfile 2).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 2).dependency).toAdr (originalInput s key dg ptr))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 6656 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3130000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 5684 :: ptr :: Nat.toB256 0 :: Nat.toB256 0 :: dg :: key ::
      Nat.toB256 2 :: tag :: S) M G) t_306b_c141 (RetW L 3030000 M S G 1) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_306b_c141
  fpay 32
  fwalk 6
  refine Reaches.callRet (j := 186) (g := t_3504_c186) rfl
    (builtinProfile_fwd fork hLb wf fp al hL hM (by omega) lo fin (by slen) (by omega)) Ret1.ret
    fun D r run => ?_
  obtain ⟨b1, x1, m1, g1, e1, af1, hg1⟩ := r
  cases e1
  obtain ⟨m1', g1', room1, keep1, at1, eq1⟩ :=
    builtinProfileRun (code := 2) (n := 6000) (by decide) ⟨wf, fp, lo, by omega⟩ run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have hm1 := St.memory_inj eq1
  have sb1 := St.state_inj eq1
  subst hx1 hm1
  have fp1 : mword m1 64 = Nat.toB256 (f + 576) := room1.free
  have fin1 : f + 576 ≤ m1.size := by
    have h := af1.fin
    rw [fp1, toNat_toB256', Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have wf := af1.wf
  have fp := fp1
  have al := af1.al
  have hM := af1.cap
  have grow1 := af1.grow
  have hcm := calc_mono hM
  have dep1 := at1.dependency
  try unfold t_3076_c141
  fpay 46
  fwalk 6
  rd (f + 384 + 96)
  rw [at1.dependencyRuntime]
  fwalk 3
  rd (f + 384 + 64)
  rw [at1.dependency]
  fwalk 2
  refine Reaches.top_eq (y := Nat.toB256 (builtinProfile 2).dependency)
    (by decide) ?_
  xhash
  rw [extHash_state sb1, hash]
  fpay 26
  fwalk 2
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  try unfold t_30a7_c141
  fpay 39
  fwalk 7
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  try unfold t_3144_c141
  fpay 39
  fwalk 7
  refine Reaches.branch_cases (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso; revert h; decide
  try unfold t_3150_c141
  fpay 41
  fwalk 7
  refine Reaches.branchTo_cases (g := t_3169_c65) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  try unfold t_3162_c141
  fpay 44
  fwalk 6
  try unfold t_3169_c65
  fwalk 3
  refine Reaches.branchTo_cases (g := t_3176_c66) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  try unfold t_316f_c65
  fpay 41
  fwalk 5
  try unfold t_3176_c66
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  try unfold t_3184_c66
  fpay 90
  fwalk 14
  rdfp
  fwalk 10
  try simp only [List.set_cons_zero, Fin.val_zero, Fin.isValue]
  refine Reaches.second_eq' (y := Nat.toB256 (f + 576 + 36)) (by wv) ?_
  refine Reaches.callRet (j := 156) (g := t_4be4_c156) rfl
    (original156_fwd (q := f + 576 + 36) (n := 5684) (f := f + 576) fork (by norm_num) hLb wf fp al hL hM
      (by omega) (by omega) (by omega) fin1 (by slen) (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, top2, fp2, af2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := originalEncoded run
  clear run
  have hm2 := St.memory_inj eq2
  have sb2 := St.state_inj eq2
  have k128 : (Bytes.toB256 [128]).toNat = 128 := by rfl
  have m128 : Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] =
      Nat.toB256 340282366920938463463374607431768211455 := by rfl
  have inp2 : toU8 (be 4 0x2bf6eda8) ++ (m2.read (f + 576 + 36) 5856).1 = originalInput s key dg ptr := by
    rw [hm2, original_read wf (by omega), k128, m128]
    rfl
  have dep2 : mword m2 (f + 384 + 64) = Nat.toB256 (builtinProfile 2).dependency := by
    rw [hm2, original_below wf (by omega) (by omega)]
    exact dep1
  have bt : bytesTop (f + 576 + 36 + 128) 5684 = f + 6468 := by unfold bytesTop; omega
  have hx2' : x2 = Nat.toB256 (f + 6468) := hx2.trans (congrArg Nat.toB256 bt)
  rw [bt] at top2
  subst hx2'
  have ok2 : Accepts s b2 (Nat.toB256 (builtinProfile 2).dependency).toAdr (originalInput s key dg ptr) :=
    ok.same (sb2.trans ((temporalAccountAccessBase_state _ _).trans sb1))
  have cm2 := calc_mono af2.cap
  clear eq2 hm2 sb2 ok
  refine Reaches.mono (tail141o_fwd (f := f) fork ok2 hLb af2.wf fp2 af2.al hL af2.cap hf
    top2 lo dep2 inp2 room (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by have := af2.grow; omega) (Nat.le_refl _), by omega⟩

/-- `_verify` for a key at `y` whose profile `id` is the built-in original
leanSPHINCS, admitted and not retired, with height 0, a one-time index 0 and a
5,684-byte proof: the pinned verifier has its pinned code hash and answers one true
word on the ABI call `originalInput`. -/
theorem verifyOriginal_fwd {y id kN dgN f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 id) (hkN : mword M (y + 32) = Nat.toB256 kN)
    (hhN : mword M (y + 128) = Nat.toB256 0)
    (gate : Gate s b id) (code2 : builtinCode id = 2)
    (hash : extHash b (Nat.toB256 (builtinProfile 2).dependency).toAdr =
      Nat.toB256 (builtinProfile 2).dependencyRuntime)
    (ok : Accepts s b (Nat.toB256 (builtinProfile 2).dependency).toAdr
      (originalInput s (Nat.toB256 kN) (Nat.toB256 dgN) ptr))
    (hidl : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 6656 ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 60)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 5684 :: ptr :: Nat.toB256 0 :: Nat.toB256 dgN :: Nat.toB256 y ::
      tag :: S) M G) t_172d_c122 (Ret0 L 3060000 M S G) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_172d_c122
  fpay 34
  fwalk 2
  rd (y)
  rw [hid]
  fwalk 3
  refine Reaches.callRet (j := 164) (g := t_1899_c164) rfl
    (admitted_fwd (L := M.size) fork rfl wf fp al (by omega) (by slen) (by omega)) Scr1.ret fun D r run => ?_
  obtain ⟨a1, x1, m1, g1, e1, sz1, sc1, hg1⟩ := r
  cases e1
  obtain ⟨a1', m1', g1', st1, _, eq1⟩ := admittedRun fork hidl wf run
  clear run
  have hx1 := (List.cons.inj (St.stack_inj eq1)).1
  have sa1 : a1.state = b.state := (St.state_inj eq1).trans st1
  rw [ite_eq_left gate.admitted] at hx1
  subst hx1
  have k1 : mword m1 (y + 32) = Nat.toB256 kN := (sc1.same _ (by omega)).trans hkN
  have h1 : mword m1 (y + 128) = Nat.toB256 0 := (sc1.same _ (by omega)).trans hhN
  have fp1 : mword m1 64 = Nat.toB256 f := (sc1.same 64 (by omega)).trans fp
  have wf1 := sc1.wf
  have cm1 : calculateMemoryGasCost m1.size = calculateMemoryGasCost M.size := by rw [sz1]
  have al1 : m1.size % 32 = 0 := by rw [sz1]; exact al
  have hM1 : m1.size ≤ L := by rw [sz1]; exact hM
  have fin1 : f ≤ m1.size := by rw [sz1]; exact fin
  have wf := wf1
  have fp := fp1
  have al := al1
  have hM := hM1
  have hcm := calc_mono hM
  try unfold t_1738_c122
  fpay 30
  fwalk 4
  refine Reaches.branchTo_cases (g := t_175d_c30) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    revert h
    decide
  try unfold t_173f_c122
  fpay 20
  fwalk 4
  wr (0)
  have v0 := vk
  carry k1 (y + 32)
  carry h1 (y + 128)
  fpay 16
  fwalk 2
  wr (32)
  carry v0 0
  carry k1 (y + 32)
  carry h1 (y + 128)
  have v32 : mword Mw 32 = Nat.toB256 5 := vk.trans (by wv)
  fpay 58
  fwalk 2
  kc (0) 64 42
  rw [kec_words v0 v32]
  sl
  rw [getStorVal_eq_sto, sto_state sa1]
  fpay 44
  fwalk 5
  try unfold t_175d_c30
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · have u := gate.unretired
    exfalso
    onorm at h
    simp only [mask8] at h
    omega
  try unfold t_1794_c30
  fpay 30
  fwalk 5
  refine Reaches.callRet (j := 138) (g := t_2ee6_c138) rfl (builtin_fwd fork (by slen) (by omega))
    Leaf1.ret fun D r run => ?_
  obtain ⟨a2, x2, g2, e2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := builtinRun run
  clear run
  have hx2 := (List.cons.inj (St.stack_inj eq2)).1
  have sa2 := St.state_inj eq2
  rw [Nat.mod_eq_of_lt hidl, code2] at hx2
  subst hx2
  try unfold t_179e_c30
  fpay 45
  fwalk 10
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_183f_c30
  fpay 64
  fwalk 6
  rd (y + 32)
  rw [k1]
  fwalk 5
  rd (y + 128)
  rw [h1]
  fwalk 3
  have sa21 : a2.state = b.state := sa2.trans ((loadState _ _ _).trans sa1)
  have ok2 := ok.same sa21
  have hash2 : extHash a2 (Nat.toB256 (builtinProfile 2).dependency).toAdr =
      Nat.toB256 (builtinProfile 2).dependencyRuntime := (extHash_state sa21 _).trans hash
  refine Reaches.callRet (j := 141) (g := t_306b_c141) rfl
    (builtin141o_fwd fork hash2 ok2 hLb wf fp al hL hM (by omega) (by omega) (by omega) (by slen)
      (by omega)) RetW.ret fun D r _ => ?_
  obtain ⟨a3, m3, g3, e3, af3, hg3⟩ := r
  cases e3
  have cm3 := calc_mono af3.cap
  have gr3 := af3.grow
  have wf := af3.wf
  have al := af3.al
  have hM := af3.cap
  try unfold t_1856_c30
  fpay 32
  fwalk 5
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso
    revert h
    decide
  try unfold t_188f_c30
  fpay 35
  fwalk 9
  exact Reaches.ret ⟨_, _, _, rfl, ⟨af3.wf, af3.al, by omega, af3.lo, af3.fin, af3.cap⟩, by omega⟩

end Blanc.Lift.FlatSafeOwner.Live
