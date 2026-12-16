import FlatV.LiveVerify
import FlatV.VoteSlice
import FlatV.BuiltinD6
import FlatV.LiveSurvival
import Jaune.KeccakSpec

/-! The built-in WOTS D6 path (code 3) of `Profiles.checkBuiltin` (entry 141),
forward: the height is 1 to 64, the index is below `2^height`, the proof has
`1240 + 24·height` bytes, its first word (the root) is nonzero with its low 64
bits zero, its second word (the seed) is below `2^128`, the key is
`keccak256(abi.encode(D6_TAG, root, seed))`, then
`computeRoot(params, seed, index, digest, proof[64:])` is encoded (158, 204) and
`_ask` (155) makes the one STATICCALL to the pinned verifier with the fixed
3,000,000 stipend. The verifier's answer is the premise `RootAnswer`: exactly
the 32-byte root on exactly those bytes. -/

namespace Blanc.Lift.FlatSafeOwner.Live
open Jaune Blanc Blanc.Lift OwnerEvm Forward Flat.Storage
set_option autoImplicit false
set_option maxHeartbeats 8000000

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The verifier at `addr` answers exactly the word `root` on `input`. -/
structure RootAnswer (s : Sevm) (b : Devm) (addr : Adr) (input : Bytes) (root : B256) : Prop where
  depth : s.depth ≠ 0
  plain : getDelegatedCodeAddress (b.state.getCode addr) = none
  regular : s.benvStat.rules.isPrecomp addr = false
  answer : Answers s b.state addr input root.toBytes

theorem RootAnswer.same {u : Devm} {addr : Adr} {input : Bytes} {root : B256}
    (ok : RootAnswer s b addr input root) (st : u.state = b.state) : RootAnswer s u addr input root :=
  ⟨ok.depth, by rw [st]; exact ok.plain, ok.regular, by rw [st]; exact ok.answer⟩

/-- The answer stays on a state that keeps the verifier's (nonempty) code. -/
theorem RootAnswer.preserved {u : Devm} {addr : Adr} {input : Bytes} {root : B256}
    (ok : RootAnswer s b addr input root) (ne : (b.getCode addr).toList ≠ []) (pr : Preserves b u) :
    RootAnswer s u addr input root := by
  have c : u.state.getCode addr = b.state.getCode addr := pr.code addr ne
  refine ⟨ok.depth, by rw [c]; exact ok.plain, ok.regular, ?_⟩
  intro msg frame same gas
  rw [c] at frame
  refine ok.answer msg frame ?_ gas
  intro x nonempty
  have h : u.state.getCode x = b.state.getCode x := pr.code x nonempty
  exact (same x (by rwa [h])).trans h

/-- The D6 facts on the proof at `ptr` that the owner checks itself: a seed
below `2^128`, a nonzero root with its low 64 bits zero, and the key equal to
the hash of the tag, the root and the seed. -/
structure D6Proof (s : Sevm) (ptr key : B256) : Prop where
  seed : (Sevm.dataWord s (Nat.toB256 32 + ptr)).toNat < 2^128
  root : Sevm.dataWord s (Nat.toB256 0 + ptr) ≠ Nat.toB256 0
  aligned : (Sevm.dataWord s (Nat.toB256 0 + ptr)).toNat % 2^64 = 0
  key : Nat.toB256 (kec (toU8 (be 32 64775454037717617619708075250042146399143719883093989842096398604732096051073) ++
    ((Sevm.dataWord s (Nat.toB256 0 + ptr)).toBytes ++
    (Sevm.dataWord s (Nat.toB256 32 + ptr) &&& Nat.toB256 340282366920938463463374607431768211455).toBytes))) = key

/-- Normalise the stack after `SWAP`s left as `List.set`. -/
macro "lsetd" : tactic => `(tactic| try simp only [List.set, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceMod])

theorem eqCheck_self (x : B256) : (x =? x) = 1 := by
  show B256.eqCheck x x = 1
  simp [B256.eqCheck]

theorem orFirst_zero {x y : B256} (h : x ||| y = 0) : x = 0 := by
  have e := congrArg B256.toNat h
  rw [B256.toNat_or, B256.toNat_zero] at e
  exact B256.toNat_inj _ _ ((Nat.or_eq_zero_iff.mp e).1.trans B256.toNat_zero.symm)

theorem shr_small {x : B256} {k : Nat} (h : x.toNat < 2^k) : x >>> k = Nat.toB256 0 := by
  conv => lhs; rw [← toB256_toNat x]
  rw [shr_eq, Nat.mod_eq_of_lt (B256.toNat_lt x), Nat.div_eq_of_lt h]

/-- A word with its low 64 bits zero keeps itself under the root mask. -/
theorem high_keep {x : B256} (h : x.toNat % 2^64 = 0) :
    x &&& Nat.toB256 115792089237316195423570985008687907853269984665640564039439137263839420088320 = x := by
  have lt := B256.toNat_lt x
  conv => lhs; rw [← toB256_toNat x]
  rw [and_eq, Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (by decide : 115792089237316195423570985008687907853269984665640564039439137263839420088320 < 2^256),
    show (115792089237316195423570985008687907853269984665640564039439137263839420088320 : Nat) =
      (2^192-1)*2^64 by decide, and_mask]
  conv => rhs; rw [← toB256_toNat x]
  congr 1
  omega

theorem lit24 : Bytes.toB256 [24] = Nat.toB256 24 := by onorm
theorem lit32 : Bytes.toB256 [32] = Nat.toB256 32 := by onorm
theorem lit64 : Bytes.toB256 [64] = Nat.toB256 64 := by onorm
theorem lit255 : Bytes.toB256 [255] = Nat.toB256 255 := by onorm
theorem litP : Bytes.toB256 [1, 175, 0, 0, 4, 24] = Nat.toB256 1851130905624 := by onorm

/-- Checked `y * x` (entry 151). -/
theorem mul151_fwd {x y : Nat} (fork : CoveredFork s.benvStat.fork) (hx : 0 < x) (hx' : x < 2^256)
    (hxy : y * x < 2^256) (room : S.length ≤ 1000) (gas : 200 ≤ G) :
    Reaches prog s (St b (Nat.toB256 x :: Nat.toB256 y :: tag :: S) M G) t_4afe_c151
      (Vote.Leaf1B M S G 200) := by
  have push := fork.rules_push0
  have e : Nat.toB256 y * Nat.toB256 x / Nat.toB256 x = Nat.toB256 y := by
    rw [mul_eq, div_eq _ _ (by omega), Nat.mod_eq_of_lt hxy, Nat.mod_eq_of_lt hx', Nat.mul_div_cancel _ hx]
  unfold t_4afe_c151
  fpay 60
  swalk 13
  rw [e]
  refine Reaches.branchTo_cases (g := t_0a22_c11) rfl (fun h => ?_) (fun _ => ?_)
  · exact absurd (orFirst_zero h) (by rw [eqCheck_self]; decide)
  try unfold t_0a22_c11
  fpay 29
  swalk 5
  exact Reaches.ret ⟨_, _, _, rfl, by omega, by omega⟩

/-- `abi.encode(params, seed, index, digest, bytes)` (entry 158) at `q`: five
head words, then the calldata bytes at `q + 160` (204). -/
theorem enc158_fwd {len cp dg idx sd par : B256} {q n f L : Nat} (fork : CoveredFork s.benvStat.fork)
    (hlen : len = Nat.toB256 n) (hn : n ≤ 32768) (hLb : L ≤ 2^32)
    (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0) (hL : L % 32 = 0)
    (hM : M.size ≤ L) (hq : q + n + 224 ≤ L) (hq96 : 96 ≤ q) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 980)
    (gas : 3800 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 q :: len :: cp :: dg :: idx :: sd :: par :: tag :: S) M G)
      t_4c09_c158 (RetP L 3800 M S G (bytesTop (q + 160) n) f) := by
  subst hlen
  have push := fork.rules_push0
  have hcm := calc_mono hM
  unfold t_4c09_c158
  fpay 20
  fwalk 3
  wr (q)
  fpay 30
  fwalk 6
  wr (q + 32)
  fpay 30
  fwalk 6
  wr (q + 64)
  fpay 30
  fwalk 4
  wr (q + 96)
  fpay 30
  fwalk 4
  wr (q + 128)
  fpay 41
  fwalk 8
  refine Reaches.callRet (j := 204) (g := t_4b15_c204) rfl
    (bytes_fwd (q := q + 160) fork (by wv) hn hLb wf fp al hL hM (by omega) (by omega) lo (by omega)
      (by slen) (by omega)) RetP.ret fun D r _ => ?_
  obtain ⟨_, _, m2, g2, e2, hx, top2, fp2, af2, hg2⟩ := r
  cases e2
  subst hx
  have cm2 := calc_mono af2.cap
  try unfold t_4c50_c158
  fpay 45
  fwalk 11
  exact Reaches.ret ⟨_, _, _, _, rfl, rfl, top2, fp2, af2.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `Profiles._ask(verifier, data, root, false)` (entry 155) when the verifier
answers exactly the word `root` on the `bytes` at `q`. -/
theorem ask155Root_fwd {q n : Nat} {ver root ex : B256} {input : Bytes} (fork : CoveredFork s.benvStat.fork)
    (hex : ex = 0) (ok : RootAnswer s b ver.toAdr input root) (wf : Mem.Wf M) (al : M.size % 32 = 0)
    (hMb : M.size ≤ 2^32) (lo : 96 ≤ q) (hq : mword M q = Nat.toB256 n) (hin : q + 32 + n ≤ M.size)
    (inp : (M.read (q + 32) n).1 = input) (room : S.length ≤ 140) (gas : 3110000 ≤ G) :
    Reaches prog s (St b (ex :: root :: Nat.toB256 q :: ver :: tag :: S) M G) t_3c21_c155
      (ScrW M S G 3010000 1) := by
  subst hex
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
  have hl : (root.toBytes.take 32).length = 32 := by
    rw [List.take_of_length_le (by rw [B256.length_toBytes])]; exact B256.length_toBytes root
  have size : ((M.extends [(q + 32, n), (0, 32)]).write 0 (root.toBytes.take 32)).size = M.size := by
    refine (Mem.size_write_of_size (len := 32) ?_ al hl).trans (memExtSize_of_le al (by omega))
    exact memExtsSize_two (j := 0) (t := 32) al hin (by omega)
  have m0 : mword ((M.extends [(q + 32, n), (0, 32)]).write 0 (root.toBytes.take 32)) 0 = root := by
    unfold mword
    rw [List.take_of_length_le (by rw [B256.length_toBytes])]
    mem_simp
    rw [sliceD_whole _ (toBytes_length _), B256.toB256_toBytes]
  have sc : Scratch M ((M.extends [(q + 32, n), (0, 32)]).write 0 (root.toBytes.take 32)) := by
    refine ⟨by mem_disch, fun j hj => ?_⟩
    unfold mword
    rw [List.take_of_length_le (by rw [B256.length_toBytes])]
    mem_simp
  generalize ((M.extends [(q + 32, n), (0, 32)]).write 0 (root.toBytes.take 32)) = m' at size m0 sc ⊢
  have al' : m'.size % 32 = 0 := by rw [size]; exact al
  clear al
  have al := al'
  fpay 93
  fwalk 13
  rd (0)
  rw [m0]
  fwalk 14
  rw [hrd]
  refine Reaches.second_eq' (y := 1) (by simp only [eqCheck_self, B256.length_toBytes]; decide) ?_
  exact Reaches.ret ⟨_, _, _, rfl, size, sc, by omega⟩

/-- The selector merge of t_33cc (`0x1a926dff << 224 | mask224 & w`) as `selWord`. -/
theorem selLit (w : Bytes) :
    Bytes.toB256 ([26, 146, 109, 255] ++ List.replicate 28 0) |||
      (Bytes.toB256 (List.replicate 28 255) &&& w.toB256) = selWord 0x1a926dff w := by
  unfold selWord
  congr 1

/-- A selector merged into the word at `i` (the other 28 bytes kept) and
everything outside the word kept: the read from `i` is the selector, then
the old bytes from `i + 4`. -/
theorem sel_read {Mo Mw : Mem} {i k sel : Nat} (hs : (toU8 (be 4 sel)).toNat = sel) (hb : sel * 2^224 < 2^256)
    (vk : mword Mw i = selWord sel (Mo.read i 32).1)
    (kb : ∀ a n, a + n ≤ i ∨ i + 32 ≤ a → (Mw.read a n).1 = (Mo.read a n).1) (hk : 28 ≤ k) :
    (Mw.read i (4 + k)).1 = toU8 (be 4 sel) ++ (Mo.read (i + 4) k).1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 28 + j := ⟨k - 28, by omega⟩
  rw [show 4 + (28 + j) = 32 + j by omega, read_split Mw i 32 j, read_word, vk,
    kb (i + 32) j (Or.inr (Nat.le_refl _)), read_split Mo (i + 4) 28 j, show i + 4 + 28 = i + 32 by omega]
  have first := read_split Mo i 4 28
  rw [first, selWord_merge hs hb (by rw [read_fst, sliceD_length]) (by rw [read_fst, sliceD_length]),
    List.append_assoc]

/-- The bytes entry 158 lays down at `g`, read back. -/
theorem d6Image_read {m : Mem} {g n : Nat} {params seed idx digest ptr : B256} (wf : Mem.Wf m)
    (hg : g + 256 + n < 2^256) :
    ((d6Image s m (Nat.toB256 g) params seed idx digest ptr (Nat.toB256 n)).read g (192 + n + pad n)).1 =
      params.toBytes ++ ((seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes ++
      ((idx &&& Nat.toB256 18446744073709551615).toBytes ++ (digest.toBytes ++ ((Nat.toB256 160).toBytes ++
      ((Nat.toB256 n).toBytes ++ (s.data.sliceD ptr.toNat n 0 ++ List.replicate (pad n) (0 : UInt8))))))) := by
  have pl : pad n < 32 := by unfold pad; omega
  rw [read_d6]
  simp only [d6Image, bytesImage]
  onorm
  simp (disch := mem_disch) only [read_write_disj, read_write_word, d6_read_pad]
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _), toBytes_toB256]

/-- Entry 158 leaves the words below `g` alone. -/
theorem d6Image_low {m : Mem} {g n j : Nat} {params seed idx digest ptr : B256} (wf : Mem.Wf m)
    (hj : j + 32 ≤ g) (hg : g + 256 + n < 2^256) :
    mword (d6Image s m (Nat.toB256 g) params seed idx digest ptr (Nat.toB256 n)) j = mword m j := by
  unfold mword
  simp only [d6Image, bytesImage]
  onorm
  simp (disch := mem_disch) only [read_write_disj]

/-- `checkBuiltin` code 3 once the key matched (t_339f): `proof[64:]` (147),
the arguments encoded at the free pointer (158), the length word, the free
pointer and the selector written, `_ask` (155) on the root, and the answer
returned. The free pointer is `F + 128`, past the hashed key words at `F`. -/
theorem d6Ask_fwd {q F N I L : Nat} {seed root v ptr ht dg key cd dep : B256}
    (fork : CoveredFork s.benvStat.fork) (hN : N ≤ 2712)
    (hq0 : 128 ≤ q) (hq : q + 96 ≤ F) (hdep : mword M (q + 64) = dep)
    (ok : RootAnswer s b dep.toAdr (d6Input s seed (Nat.toB256 I) dg ptr N) root)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 (F + 128)) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : F + 3200 ≤ L) (lo : 128 ≤ F) (fin : F + 128 ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3118000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (seed :: root :: Nat.toB256 q :: v :: Nat.toB256 (64 + N) :: ptr :: ht ::
      Nat.toB256 I :: dg :: key :: cd :: tag :: S) M G) t_339f_c72 (RetW L 3015000 M S G 1) := by
  have push := fork.rules_push0
  have hcm := calc_mono hM
  have pl : pad N < 32 := by unfold pad; omega
  have hp : N + pad N = (N + 31) / 32 * 32 := by unfold pad; omega
  have hbt : bytesTop (F + 164 + 160) N = F + 356 + (N + 31) / 32 * 32 := by unfold bytesTop; omega
  unfold t_339f_c72
  fpay 50
  fwalk 12
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (Vote.slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Vote.Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨-, -, g1', eq1⟩ := sliceRun run
  have sb1 := St.state_inj eq1
  obtain ⟨rfl, rfl⟩ := Vote.pin2 eq1
  clear eq1 run
  try unfold t_33b7_c72
  refine Reaches.top_eq (y := Nat.toB256 N) (by vlit) ?_
  refine Reaches.second_eq' (y := Nat.toB256 64 + ptr) (by rw [lit64]) ?_
  rw [litP]
  fpay 60
  fwalk 2
  rdfp
  fwalk 10
  lsetd
  refine Reaches.top_eq (y := Nat.toB256 (F + 164)) (by wv) ?_
  fwalk 1
  refine Reaches.callRet (j := 158) (g := t_4c09_c158) rfl
    (enc158_fwd (q := F + 164) (n := N) (f := F + 128) fork rfl (by omega) hLb wf fp al hL hM
      (by omega) (by omega) (by omega) fin (by slen) (by omega)) RetP.ret fun D r run => ?_
  obtain ⟨b2, x2, m2, g2, e2, hx2, top2, fp2, af2, hg2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := d6Encoded run
  clear run
  have hm2 := St.memory_inj eq2
  have sb2 := St.state_inj eq2
  clear eq2
  subst hx2
  have rd2 := d6Image_read (s := s) (m := M) (g := F + 164) (n := N) (params := Nat.toB256 1851130905624)
    (seed := seed) (idx := Nat.toB256 I) (digest := dg) (ptr := Nat.toB256 64 + ptr) wf (by omega)
  rw [← hm2] at rd2
  have dep2 : mword m2 (q + 64) = dep := by
    rw [hm2, d6Image_low (g := F + 164) (n := N) (j := q + 64) wf (by omega) (by omega)]
    exact hdep
  clear hm2
  have wf := af2.wf
  have al := af2.al
  have hM := af2.cap
  have grow2 := af2.grow
  have hcm := calc_mono hM
  have fp := fp2
  try unfold t_33cc_c72
  fpay 30
  fwalk 3
  rdfp
  fwalk 6
  wrb (F + 128)
  have len4 : mword Mw (F + 128) = Nat.toB256 (4 + (192 + N + pad N)) := by
    rw [vk, hbt]
    onorm
    apply toB256_congr
    simp only [Nat.reducePow]
    omega
  have rd3 := (kb (F + 164) (192 + N + pad N) (by omega)).trans rd2
  carry dep2 (q + 64)
  fpay 10
  fwalk 2
  lsetd
  wrfpb (bytesTop (F + 164 + 160) N)
  carry len4 (F + 128)
  carry dep2 (q + 64)
  have rd4 := (kb (F + 164) (192 + N + pad N) (by omega)).trans rd3
  fpay 20
  fwalk 4
  rd (F + 160)
  fpay 20
  fwalk 5
  lsetd
  wrb (F + 160)
  have inp := sel_read (i := F + 160) (k := 192 + N + pad N) (sel := 0x1a926dff)
    (by decide) (by decide) (vk.trans (selLit _)) kb (by omega)
  rw [show F + 160 + 4 = F + 164 by omega, rd4] at inp
  have inp' : (Mw.read (F + 128 + 32) (4 + (192 + N + pad N))).1 = d6Input s seed (Nat.toB256 I) dg ptr N := by
    rw [show F + 128 + 32 = F + 160 by omega, inp]
    rfl
  carry len4 (F + 128)
  carry dep2 (q + 64)
  fpay 60
  fwalk 2
  rd (q + 64)
  rw [dep2]
  fwalk 9
  lsetd
  refine Reaches.callRet (j := 155) (g := t_3c21_c155) rfl
    (ask155Root_fwd (q := F + 128) (n := 4 + (192 + N + pad N)) fork rfl (ok.same (sb2.trans sb1)) wf al
      (by omega) (by omega) len4 (by omega) inp' (by slen) (by omega)) ScrW.ret fun D r _ => ?_
  obtain ⟨b5, m5, g5, e5, sz5, sc5, hg5⟩ := r
  cases e5
  have cm5 := congrArg calculateMemoryGasCost sz5
  try unfold t_3454_c72
  fpay 60
  fwalk 3
  lsetd
  fwalk 12
  exact Reaches.ret ⟨_, _, _, rfl, After.of sc5.wf (by rw [sz5]; exact al) (by omega)
    ((sc5.same 64 (by omega)).trans fp) (by omega) (by omega) (by omega) hLb, by omega⟩

/-- `checkBuiltin` code 3 after the length test (t_32a5): the root and the seed
are read from the proof (147, 148), checked, hashed with the tag at the free
pointer and compared with the key; then `d6Ask_fwd`. -/
theorem d6Key_fwd {q F N I L : Nat} {v ptr ht dg key cd dep : B256}
    (fork : CoveredFork s.benvStat.fork) (hN : N ≤ 2712) (proof : D6Proof s ptr key)
    (hq0 : 128 ≤ q) (hq : q + 96 ≤ F) (hdep : mword M (q + 64) = dep)
    (ok : RootAnswer s b dep.toAdr
      (d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) (Nat.toB256 I) dg ptr N)
      (Sevm.dataWord s (Nat.toB256 0 + ptr)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 F) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : F + 3300 ≤ L) (lo : 128 ≤ F) (fin : F ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3122000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 q :: v :: Nat.toB256 (64 + N) :: ptr :: ht :: Nat.toB256 I ::
      dg :: key :: cd :: tag :: S) M G) t_32a5_c69 (RetW L 3020000 M S G 1) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  unfold t_32a5_c69
  fpay 40
  fwalk 8
  rw [zero_b256]
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (Vote.slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Vote.Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨-, -, g1', eq1⟩ := sliceRun run
  have sb1 := St.state_inj eq1
  obtain ⟨rfl, rfl⟩ := Vote.pin2 eq1
  clear eq1 run
  try unfold t_32b3_c69
  fpay 20
  fwalk 3
  lsetd
  refine Reaches.second_eq' (y := Nat.toB256 32) (by vlit) ?_
  fwalk 1
  refine Reaches.callRet (j := 148) (g := t_4812_c148) rfl
    (Vote.load148 fork (by slen) (by omega)) Vote.Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e2, hg2, le2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := wordRun (by vnum) run
  have sb2 := St.state_inj eq2
  obtain rfl := Vote.pin1 eq2
  clear eq2 run
  try unfold t_32bc_c69
  fpay 50
  fwalk 10
  refine Reaches.callRet (j := 147) (g := t_47eb_c147) rfl
    (Vote.slice147 fork (by vnum) (by vnum) (by slen) (by omega)) Vote.Leaf2B.ret fun D r run => ?_
  obtain ⟨_, _, _, _, e3, hg3, le3⟩ := r
  cases e3
  obtain ⟨-, -, g3', eq3⟩ := sliceRun run
  have sb3 := St.state_inj eq3
  obtain ⟨rfl, rfl⟩ := Vote.pin2 eq3
  clear eq3 run
  try unfold t_32cd_c69
  fpay 20
  fwalk 3
  lsetd
  refine Reaches.top_eq (y := Nat.toB256 32 + ptr) (by rw [lit32]) ?_
  refine Reaches.second_eq' (y := Nat.toB256 32) (by vlit) ?_
  fwalk 1
  refine Reaches.callRet (j := 148) (g := t_4812_c148) rfl
    (Vote.load148 fork (by slen) (by omega)) Vote.Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e4, hg4, le4⟩ := r
  cases e4
  obtain ⟨g4', eq4⟩ := wordRun (by vnum) run
  have sb4 := St.state_inj eq4
  obtain rfl := Vote.pin1 eq4
  clear eq4 run
  try unfold t_32d6_c69
  fpay 60
  fwalk 11
  refine Reaches.branchTo_cases (g := t_32e8_c70) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    exact h (by rw [show (Bytes.toB256 [128]).toNat = 128 by onorm, shr_small proof.seed]; decide)
  try unfold t_32e5_c69
  fpay 40
  fwalk 3
  try unfold t_32e8_c70
  fwalk 3
  refine Reaches.branchTo_cases (g := t_3315_c71) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exact absurd ((eqCheck_ne_zero h).trans zero_b256) proof.root
  try unfold t_32ee_c70
  fpay 50
  fwalk 7
  try unfold t_3315_c71
  fwalk 3
  refine Reaches.branchTo_cases (g := t_338f_c72) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exfalso
    onorm at h
    exact eqCheck_eq_zero (eqCheck_ne_zero h) (high_keep proof.aligned).symm
  try unfold t_331b_c71
  fpay 30
  fwalk 7
  rdfp
  fpay 20
  fwalk 4
  wr (F + 32)
  have w1 : mword Mw (F + 32) =
      Nat.toB256 64775454037717617619708075250042146399143719883093989842096398604732096051073 :=
    vk.trans (by onorm)
  carry hdep (q + 64)
  fpay 20
  fwalk 5
  wr (F + 64)
  have w2 := vk
  carry w1 (F + 32)
  carry hdep (q + 64)
  fpay 20
  fwalk 6
  wr (F + 96)
  have w3 : mword Mw (F + 96) =
      Sevm.dataWord s (Nat.toB256 32 + ptr) &&& Nat.toB256 340282366920938463463374607431768211455 :=
    vk.trans (by congr 1)
  carry w1 (F + 32)
  carry w2 (F + 64)
  carry hdep (q + 64)
  fpay 20
  fwalk 5
  rdfp
  fpay 20
  fwalk 6
  wr (F)
  have v0 : mword Mw F = Nat.toB256 96 := vk.trans (by wv)
  carry w1 (F + 32)
  carry w2 (F + 64)
  carry w3 (F + 96)
  carry hdep (q + 64)
  fpay 10
  fwalk 2
  wrfp (F + 128)
  carry v0 F
  carry w1 (F + 32)
  carry w2 (F + 64)
  carry w3 (F + 96)
  carry hdep (q + 64)
  fpay 70
  fwalk 1
  rd (F)
  rw [v0]
  fwalk 3
  kc (F + 32) 96 48
  have hK : Bytes.keccak (Mw.read (F + 32) 96).1 = key := by
    rw [read_words3, show F + 32 + 32 = F + 64 by omega, show F + 32 + 64 = F + 96 by omega, w1, w2, w3,
      keccak_eq, toBytes_toB256]
    exact proof.key
  rw [hK]
  fpay 30
  fwalk 6
  lsetd
  refine Reaches.jump (g := t_338c_c157) rfl ?_
  try unfold t_338c_c157
  fpay 40
  fwalk 3
  rw [eqCheck_self]
  try unfold t_338f_c72
  fwalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  refine Reaches.mono (d6Ask_fwd fork hN hq0 hq hdep (ok.same (sb4.trans (sb3.trans (sb2.trans sb1))))
    hLb wf fp al hL hM (by omega) lo (by omega) (by slen) (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by omega) (Nat.le_refl _), by omega⟩

/-- `checkBuiltin` code 3 from its first test (t_3247): the height is 1 to 64,
the index is below `2^height` and the proof has `1240 + 24·height` bytes
(151, 149); then `d6Key_fwd`. -/
theorem d6_fwd {q f H I L : Nat} {ptr dg key cd v dep : B256} (fork : CoveredFork s.benvStat.fork)
    (hH0 : 1 ≤ H) (hH : H ≤ 64) (hI : I < 2^H) (proof : D6Proof s ptr key)
    (hq0 : 128 ≤ q) (hq : q + 96 ≤ f) (hdep : mword M (q + 64) = dep)
    (ok : RootAnswer s b dep.toAdr
      (d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) (Nat.toB256 I) dg ptr (H * 24 + 1176))
      (Sevm.dataWord s (Nat.toB256 0 + ptr)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 3300 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3125000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 q :: v :: Nat.toB256 (64 + (H * 24 + 1176)) :: ptr ::
      Nat.toB256 H :: Nat.toB256 I :: dg :: key :: cd :: tag :: S) M G) t_3247_c141
      (RetW L 3025000 M S G 1) := by
  have push := fork.rules_push0
  have shifts := fork.rules_shifts
  have hcm := calc_mono hM
  have hI64 : I < 2^64 := lt_of_lt_of_le hI (Nat.pow_le_pow_right (by decide) hH)
  have h8 : Nat.toB256 H &&& Bytes.toB256 [255] = Nat.toB256 H := by onorm
  have h8' : Bytes.toB256 [255] &&& Nat.toB256 H = Nat.toB256 H := by
    rw [lit255, low8', toNat_toB256', Nat.mod_eq_of_lt (by omega : H < 2^256),
      Nat.mod_eq_of_lt (by omega : H < 256)]
  have hI8 : Nat.toB256 I &&& Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255] = Nat.toB256 I := by
    onorm
  unfold t_3247_c141
  fpay 40
  swalk 7
  rw [h8]
  refine Reaches.branchTo_cases (g := t_325a_c67) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · bad
  try unfold t_3252_c141
  fpay 40
  swalk 6
  rw [h8']
  try unfold t_325a_c67
  swalk 3
  refine Reaches.branchTo_cases (g := t_3273_c68) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · exact absurd (Vote.gtCheck_zero (by vnum)) h
  try unfold t_3260_c67
  fpay 60
  swalk 10
  rw [h8, hI8]
  try unfold t_3273_c68
  swalk 3
  refine Reaches.branchTo_cases (g := t_3297_c69) rfl (fun _ => ?_) (fun h => ?_)
  swap
  · apply absurd _ h
    rw [toNat_toB256', Nat.mod_eq_of_lt (by omega : H < 2^256),
      shr_small (x := Nat.toB256 I) (k := H) (by rw [toNat_toB256', Nat.mod_eq_of_lt (lt_trans hI64 (by decide))]; exact hI)]
    decide
  try unfold t_3279_c68
  fpay 40
  swalk 7
  rw [h8]
  refine Reaches.second_eq' (y := Nat.toB256 24) lit24 ?_
  refine Reaches.callRet (j := 151) (g := t_4afe_c151) rfl
    (mul151_fwd fork (by decide) (by decide) (by omega) (by slen) (by omega)) Vote.Leaf1B.ret
    fun D r run => ?_
  obtain ⟨_, _, _, e1, hg1, le1⟩ := r
  cases e1
  obtain ⟨g1', eq1⟩ := mulRun run
  have sb1 := St.state_inj eq1
  obtain rfl := Vote.pin1 eq1
  clear eq1 run
  try unfold t_3287_c68
  fpay 30
  swalk 5
  refine Reaches.callRet (j := 149) (g := t_484e_c149) rfl
    (Vote.add149 fork (by vnum) (by slen) (by omega)) Vote.Leaf1B.ret fun D r run => ?_
  obtain ⟨_, _, _, e2, hg2, le2⟩ := r
  cases e2
  obtain ⟨g2', eq2⟩ := plusRun run
  have sb2 := St.state_inj eq2
  obtain rfl := Vote.pin1 eq2
  clear eq2 run
  refine Reaches.top_eq (y := Nat.toB256 (64 + (H * 24 + 1176))) (by vlit) ?_
  try unfold t_3293_c68
  fpay 40
  swalk 4
  rw [eqCheck_self]
  try unfold t_3297_c69
  swalk 3
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  refine Reaches.mono (d6Key_fwd (N := H * 24 + 1176) fork (by omega) proof hq0 hq hdep
    (ok.same (sb2.trans sb1)) hLb wf fp al hL hM hf lo fin (by slen) (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6, by omega⟩

/-- `Profiles.checkBuiltin` (entry 141) for code 3 (WOTS D6): the pinned verifier
has its pinned code hash, the height is 1 to 64, the index is below `2^height`,
the proof has `1240 + 24·height` bytes and passes the owner's own checks, and the
verifier answers the root on `computeRoot(params, seed, index, digest, proof[64:])`. -/
theorem builtin141D6_fwd {f L H I : Nat} {ptr dg key : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hash : extHash b (Nat.toB256 (builtinProfile 3).dependency).toAdr =
      Nat.toB256 (builtinProfile 3).dependencyRuntime)
    (hH0 : 1 ≤ H) (hH : H ≤ 64) (hI : I < 2^H) (proof : D6Proof s ptr key)
    (ok : RootAnswer s b (Nat.toB256 (builtinProfile 3).dependency).toAdr
      (d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) (Nat.toB256 I) dg ptr (H * 24 + 1176))
      (Sevm.dataWord s (Nat.toB256 0 + ptr)))
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (lo : 128 ≤ f) (fin : f ≤ M.size)
    (room : S.length ≤ 70)
    (gas : 3130000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 (64 + (H * 24 + 1176)) :: ptr :: Nat.toB256 H :: Nat.toB256 I :: dg :: key ::
      Nat.toB256 3 :: tag :: S) M G) t_306b_c141 (RetW L 3030000 M S G 1) := by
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
    builtinProfileRun (code := 3) (n := 4900) (by decide) ⟨wf, fp, lo, by omega⟩ run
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
  try unfold t_3076_c141
  fpay 46
  fwalk 6
  rd (f + 384 + 96)
  rw [at1.dependencyRuntime]
  fwalk 3
  rd (f + 384 + 64)
  rw [at1.dependency]
  fwalk 2
  refine Reaches.top_eq (y := Nat.toB256 (builtinProfile 3).dependency)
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
  refine Reaches.branch_cases (fun h => ?_) (fun _ => ?_)
  · exfalso; revert h; decide
  lsetd
  refine Reaches.mono (d6_fwd (q := f + 384) (f := f + 576) fork hH0 hH hI proof (by omega) (by omega)
    at1.dependency (ok.same ((temporalAccountAccessBase_state _ _).trans sb1)) hLb wf fp al hL hM (by omega) (by omega) fin1 (by slen) (by omega)) fun o h => ?_
  obtain ⟨b6, m6, g6, e6, af6, hg6⟩ := h
  exact ⟨b6, m6, g6, e6, af6.trans (by omega) (Nat.le_refl _), by omega⟩

/-- What `_verify` needs to accept a proof for a WOTS D6 key (built-in code 3)
of material `kN` and height `hN`, a digest `dgN`, a one-time index `iN` and the
`n` proof bytes at `ptr`. -/
structure D6Verifies (s : Sevm) (b : Devm) (id kN hN dgN iN n : Nat) (ptr : B256) : Prop where
  code : builtinCode id = 3
  depth : 1 ≤ hN ∧ hN ≤ 64
  index : iN < 2^hN
  length : n = 64 + (hN * 24 + 1176)
  pinned : extHash b (Nat.toB256 (builtinProfile 3).dependency).toAdr =
    Nat.toB256 (builtinProfile 3).dependencyRuntime
  proof : D6Proof s ptr (Nat.toB256 kN)
  answer : RootAnswer s b (Nat.toB256 (builtinProfile 3).dependency).toAdr
    (d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) (Nat.toB256 iN) (Nat.toB256 dgN) ptr (hN * 24 + 1176))
    (Sevm.dataWord s (Nat.toB256 0 + ptr))

theorem D6Verifies.state {a : Devm} {id kN hN dgN iN n : Nat} {ptr : B256} (h : a.state = b.state)
    (v : D6Verifies s b id kN hN dgN iN n ptr) : D6Verifies s a id kN hN dgN iN n ptr :=
  ⟨v.code, v.depth, v.index, v.length, (extHash_state h _).trans v.pinned, v.proof, v.answer.same h⟩

/-- An account whose code hash is the pinned D6 verifier's has code. -/
theorem pinned3_code {x : Adr} (h : extHash b x = Nat.toB256 (builtinProfile 3).dependencyRuntime) :
    (b.getCode x).toList ≠ [] := by
  intro e
  have sz : (b.getCode x).size = 0 := by rw [ByteArray.size_eq_length_toList, e]; rfl
  unfold extHash at h
  split at h
  · exact absurd h (by decide +kernel)
  · rw [ByteArray.keccak_eq_fips_of_le 0 _ _ (by omega), List.drop_zero, sz, List.take_zero,
      ← Bytes.keccak_eq_fips] at h
    exact absurd h (by decide +kernel)

/-- The D6 facts hold on every state with `b`'s storage and nonempty code
(the pinned hash says the verifier has code, so its code and answer stay). -/
theorem D6Verifies.preserved {a : Devm} {id kN hN dgN iN n : Nat} {ptr : B256}
    (v : D6Verifies s b id kN hN dgN iN n ptr) (pr : Preserves b a) : D6Verifies s a id kN hN dgN iN n ptr :=
  have ne := pinned3_code v.pinned
  ⟨v.code, v.depth, v.index, v.length, (extHash_kept ne (pr.code _ ne)).trans v.pinned, v.proof,
    v.answer.preserved ne pr⟩

/-- `_verify` for a key at `y` whose profile `id` is the built-in WOTS D6,
admitted and not retired, with height `hN` (1 to 64), one-time index `iN` and
`n = 1240 + 24·hN` proof bytes. -/
theorem verifyD6_fwd {y id kN hN n iN dgN f L : Nat} {ptr : B256}
    (fork : CoveredFork s.benvStat.fork)
    (hy : 128 ≤ y) (hyf : y + 192 ≤ f)
    (hid : mword M y = Nat.toB256 id) (hkN : mword M (y + 32) = Nat.toB256 kN)
    (hhN : mword M (y + 128) = Nat.toB256 hN)
    (gate : Gate s b id) (v : D6Verifies s b id kN hN dgN iN n ptr)
    (hidl : id < 2^256)
    (hLb : L ≤ 2^32) (wf : Mem.Wf M) (fp : mword M 64 = Nat.toB256 f) (al : M.size % 32 = 0)
    (hL : L % 32 = 0) (hM : M.size ≤ L) (hf : f + 5400 ≤ L) (fin : f ≤ M.size)
    (room : S.length ≤ 60)
    (gas : 3160000 + calculateMemoryGasCost L ≤ G + calculateMemoryGasCost M.size) :
    Reaches prog s (St b (Nat.toB256 n :: ptr :: Nat.toB256 iN :: Nat.toB256 dgN :: Nat.toB256 y ::
      tag :: S) M G) t_172d_c122 (Ret0 L 3060000 M S G) := by
  obtain ⟨code3, ⟨hH0, hH⟩, hI, hn, hash, proof, ok⟩ := v
  subst hn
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
  have h1 : mword m1 (y + 128) = Nat.toB256 hN := (sc1.same _ (by omega)).trans hhN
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
  rw [Nat.mod_eq_of_lt hidl, code3] at hx2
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
  have hash2 : extHash a2 (Nat.toB256 (builtinProfile 3).dependency).toAdr =
      Nat.toB256 (builtinProfile 3).dependencyRuntime := (extHash_state sa21 _).trans hash
  refine Reaches.callRet (j := 141) (g := t_306b_c141) rfl
    (builtin141D6_fwd fork hash2 hH0 hH hI proof ok2 hLb wf fp al hL hM (by omega) (by omega) (by omega)
      (by slen) (by omega)) RetW.ret fun D r _ => ?_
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
