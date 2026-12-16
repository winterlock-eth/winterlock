import FlatV.BuiltinOriginal

/-! Built-in WOTS D6 (code 3) in `Profiles.checkBuiltin`: height 1 to 64, the index
below `2^height`, exactly `1240 + 24·height` proof bytes, a 128-bit seed, a nonzero
root whose low 64 bits are zero, and the key equal to
`keccak256(abi.encode(D6_TAG, root, seed))`; then one ABI call straight to the pinned
verifier, `computeRoot(params, seed, index, digest, proof[64:])` with selector
0x1a926dff, whose first returned word must be the root. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

theorem not_gt {x y : B256} (h : (x >? y) =? Nat.toB256 0 ≠ Nat.toB256 0) : x.toNat ≤ y.toNat := by
  have e := eqCheck_ne_zero h
  rw [← toB256_toNat x, ← toB256_toNat y, gtCheck_eq] at e
  have := B256.toNat_lt x
  have := B256.toNat_lt y
  split at e
  · exact absurd e (by decide)
  · omega

theorem not_lt {x y : B256} (h : (x <? y) =? Nat.toB256 0 ≠ Nat.toB256 0) : y.toNat ≤ x.toNat := by
  have e := eqCheck_ne_zero h
  rw [← toB256_toNat x, ← toB256_toNat y, ltCheck_eq] at e
  have := B256.toNat_lt x
  have := B256.toNat_lt y
  split at e
  · exact absurd e (by decide)
  · omega

theorem gt_zero {x y : B256} (h : (x >? y) = Nat.toB256 0) : x.toNat ≤ y.toNat := by
  rw [← toB256_toNat x, ← toB256_toNat y, gtCheck_eq] at h
  have := B256.toNat_lt x
  have := B256.toNat_lt y
  split at h
  · exact absurd h (by decide)
  · omega

theorem low_bits (x : B256) (k : Nat) (hk : k ≤ 256) :
    x &&& Nat.toB256 (2^k-1) = Nat.toB256 (x.toNat % 2^k) := by
  conv_lhs => rw [← toB256_toNat x]
  have lt := B256.toNat_lt x
  have pk : 2^k ≤ 2^256 := Nat.pow_le_pow_right (by decide) hk
  rw [and_eq, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt (by omega : 2^k-1 < 2^256), and_low_mask]

theorem low8 (x : B256) : x &&& Nat.toB256 255 = Nat.toB256 (x.toNat % 256) :=
  low_bits x 8 (by decide)

theorem low8' (x : B256) : Nat.toB256 255 &&& x = Nat.toB256 (x.toNat % 256) := by
  rw [← low8 x, ← toB256_toNat x, and_eq, and_eq, Nat.land_comm]

theorem low64 (x : B256) : x &&& Nat.toB256 18446744073709551615 = Nat.toB256 (x.toNat % 2^64) :=
  low_bits x 64 (by decide)

theorem low128 (x : B256) :
    x &&& Nat.toB256 340282366920938463463374607431768211455 = Nat.toB256 (x.toNat % 2^128) :=
  low_bits x 128 (by decide)

/-- Solidity's rounding of a byte length up to whole words. -/
theorem round_nat (l : Nat) (h : l < 2^255) :
    (l + 31 &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904) = l + pad l := by
  rw [show (115792089237316195423570985008687907853269984665640564039457584007913129639904 : Nat) =
    (2^251-1)*2^5 by decide, and_mask]
  unfold pad
  omega

theorem round_word (l : Nat) (h : l < 2^255) :
    (Nat.toB256 l + Nat.toB256 31 &&& Nat.toB256 115792089237316195423570985008687907853269984665640564039457584007913129639904) =
      Nat.toB256 (l + pad l) := by
  rw [add_eq, and_eq, Nat.mod_eq_of_lt (by omega : l + 31 < 2^256),
    Nat.mod_eq_of_lt (by decide : 115792089237316195423570985008687907853269984665640564039457584007913129639904 < 2^256),
    round_nat l h]

/-- `proof[start:stop]` on a calldata slice (entry 147): both bounds checked. -/
theorem sliceRun {ptr len start stop : B256}
    (run : SFunc.Run prog s (St b (ptr :: len :: start :: stop :: tag :: S) M G) t_47eb_c147 (.returned d)) :
    start.toNat ≤ stop.toNat ∧ stop.toNat ≤ len.toNat ∧
      ∃ g, d = St b (Nat.toB256 (stop.toNat - start.toNat) :: (start + ptr) :: S) M g := by
  have p := run.cut
  ow at p
  obr p with h1
  ow at p
  obr p with h2
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  onorm at h1 h2
  have a := not_gt h1
  have e : stop - start = Nat.toB256 (stop.toNat - start.toNat) := by
    conv_lhs => rw [← toB256_toNat stop, ← toB256_toNat start]
    exact Nat.toB256_sub_toB256 a (B256.toNat_lt stop)
  exact ⟨a,not_gt h2,g,by rw [e]; rfl⟩

/-- `bytes32(slice)` (entry 148) on a slice of at least 32 bytes: the calldata word. -/
theorem wordRun {ptr len : B256} (hl : 32 ≤ len.toNat)
    (run : SFunc.Run prog s (St b (ptr :: len :: tag :: S) M G) t_4812_c148 (.returned d)) :
    ∃ g, d = St b (Sevm.dataWord s ptr :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with h1
  · onorm at h1
    have c := eqCheck_eq_zero h1
    rw [← toB256_toNat len, ltCheck_eq] at c
    have := B256.toNat_lt len
    split at c
    · omega
    · exact absurd rfl c
  · ow at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    exact ⟨g,rfl⟩

/-- Checked multiplication (entry 151); an overflow panics. -/
theorem mulRun {x y : B256}
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_4afe_c151 (.returned d)) :
    ∃ g, d = St b (y * x :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with h1
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  · ow at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    exact ⟨g,rfl⟩

/-- Checked addition (entry 149); an overflow panics. -/
theorem plusRun {x y : B256}
    (run : SFunc.Run prog s (St b (x :: y :: tag :: S) M G) t_484e_c149 (.returned d)) :
    ∃ g, d = St b ((y + x) :: S) M g := by
  have p := run.cut
  ow at p
  obrto p with h1
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  · ow at p
    obtain ⟨g,eq⟩ := ric_ret p
    cases eq
    exact ⟨g,rfl⟩

/-- The words of `abi.encode(params, seed, index, digest, proof[64:])` laid down by entry 158
(seed to 128 bits, index to 64 bits, as the ABI encoder cleans them). -/
def d6Image (s : Sevm) (m : Mem) (pos params seed idx digest ptr len : B256) : Mem :=
  bytesImage s (((((m.write pos.toNat params.toBytes).write (pos + Nat.toB256 32).toNat
    (seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes).write (pos + Nat.toB256 64).toNat
    (idx &&& Nat.toB256 18446744073709551615).toBytes).write (pos + Nat.toB256 96).toNat digest.toBytes).write
    (pos + Nat.toB256 128).toNat (Nat.toB256 160).toBytes) (pos + Nat.toB256 160) ptr len

theorem d6Encoded {pos len ptr digest idx seed params : B256}
    (run : SFunc.Run prog s (St b (pos :: len :: ptr :: digest :: idx :: seed :: params :: tag :: S) M G)
      t_4c09_c158 (.returned d)) :
    ∃ g, d = St b (bytesEnd (pos + Nat.toB256 160) len :: S) (d6Image s M pos params seed idx digest ptr len) g := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 204) (by decide) rfl p
  obtain ⟨_,rfl⟩ := bytesEncoded e
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

theorem d6_read_pad {m : Mem} {i l : Nat} (wf : Mem.Wf m) :
    ((m.write i (Nat.toB256 0).toBytes).read i (pad l)).1 = List.replicate (pad l) (0 : UInt8) := by
  have le : pad l ≤ 32 := by unfold pad; omega
  rw [read_write wf, slice_write_prefix _ _ _ _ (by rw [B256.length_toBytes]; exact le),
    show (Nat.toB256 0).toBytes = List.replicate 32 (0 : UInt8) by decide,
    List.take_replicate, min_eq_left le]

/-- The memory once the D6 key is hashed at `f` (tag, root, seed; free pointer `f+128`), entry 158
has encoded the arguments at `f+164` and the length word and free pointer of the call are written. -/
def d6Args (s : Sevm) (M : Mem) (f L : Nat) (root seed idx digest ptr : B256) : Mem :=
  ((((((((((((((((((((M.extend 64 32).write (f + 32) (Nat.toB256 64775454037717617619708075250042146399143719883093989842096398604732096051073).toBytes).write (f + 64) root.toBytes).write (f + 96) (seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes).extend 64 32).write f (Nat.toB256 96).toBytes).write 64 (Nat.toB256 (128 + f)).toBytes).extend f 32).extend (32 + f) 96).extend 64 32).write (36 + (128 + f)) (Nat.toB256 1851130905624).toBytes).write (36 + (128 + f) + 32) (seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes).write (36 + (128 + f) + 64) (idx &&& Nat.toB256 18446744073709551615).toBytes).write (36 + (128 + f) + 96) digest.toBytes).write (36 + (128 + f) + 128) (Nat.toB256 160).toBytes).write (36 + (128 + f) + 160) (Nat.toB256 L).toBytes).write (36 + (128 + f) + 160 + 32) (List.sliceD s.data (Nat.toB256 64 + ptr).toNat L 0)).write (36 + (128 + f) + 160 + L + 32) (Nat.toB256 0).toBytes).extend 64 32).write (128 + f) (Nat.toB256 (4 + (192 + L + pad L))).toBytes).write 64 (Nat.toB256 (36 + (128 + f) + 160 + (L + pad L) + 32)).toBytes

/-- `abi.encodeWithSelector(0x1a926dff, D6 params, seed, index, digest, proof[64:])`. -/
def d6Input (s : Sevm) (seed idx digest ptr : B256) (L : Nat) : Bytes :=
  toU8 (be 4 0x1a926dff) ++ ((Nat.toB256 1851130905624).toBytes ++
    ((seed &&& Nat.toB256 340282366920938463463374607431768211455).toBytes ++
    ((idx &&& Nat.toB256 18446744073709551615).toBytes ++ (digest.toBytes ++ ((Nat.toB256 160).toBytes ++
    ((Nat.toB256 L).toBytes ++ (s.data.sliceD (Nat.toB256 64 + ptr).toNat L 0 ++
    List.replicate (pad L) (0 : UInt8))))))))

theorem read_d6 (m : Mem) (g L : Nat) : (m.read g (192 + L + pad L)).1 = (m.read g 32).1 ++
    ((m.read (g + 32) 32).1 ++ ((m.read (g + 64) 32).1 ++ ((m.read (g + 96) 32).1 ++ ((m.read (g + 128) 32).1 ++
    ((m.read (g + 160) 32).1 ++ ((m.read (g + 160 + 32) L).1 ++ (m.read (g + 160 + L + 32) (pad L)).1)))))) := by
  rw [show 192 + L + pad L = 32 + (32 + (32 + (32 + (32 + (32 + (L + pad L)))))) by omega, read_split, read_split,
    read_split, read_split, read_split, read_split, read_split,
    show g + 32 + 32 = g + 64 by omega, show g + 64 + 32 = g + 96 by omega, show g + 96 + 32 = g + 128 by omega,
    show g + 128 + 32 = g + 160 by omega, show g + 160 + 32 + L = g + 160 + L + 32 by omega]

theorem d6Memory {m3 : Mem} {q f n L : Nat} {root seed idx digest ptr : B256} (wf : Mem.Wf M)
    (lo : 128 ≤ f) (hi : f + (askSpace + n) < 2^256) (hL : L ≤ 2712)
    (hm3 : (((d6Args s M f L root seed idx digest ptr).extend (128 + f + 32) 32).write (128 + f + 32)
      (selWord 0x1a926dff ((d6Args s M f L root seed idx digest ptr).read (128 + f + 32) 32).1).toBytes).extend
      (q + 64) 32 = m3) :
    Mem.Wf m3 ∧ Room m3 (36 + (128 + f) + 160 + (L + pad L) + 32) n ∧ Keeps M m3 f ∧
      askInput m3 (Nat.toB256 (128 + f)) = d6Input s seed idx digest ptr L := by
  unfold askSpace at hi
  have pl : pad L < 32 := by unfold pad; omega
  have w2 : Mem.Wf (d6Args s M f L root seed idx digest ptr) := by unfold d6Args; mem_disch
  have w3 : Mem.Wf m3 := by rw [← hm3]; mem_disch
  have len : ((d6Args s M f L root seed idx digest ptr).read (128 + f) 32).1.toB256.toNat = 4 + (192 + L + pad L) := by
    unfold d6Args
    mem_simp
    rw [toNat_toB256']
    simp only [Nat.reducePow] at hi ⊢
    omega
  refine ⟨w3,⟨w3,?_,by omega,by omega⟩,?_,?_⟩
  · rw [← hm3]
    simp (disch := mem_disch) only [read_extend, read_write_disj]
    unfold d6Args
    mem_simp
  · intro i l u
    rw [← hm3]
    unfold mword
    simp (disch := mem_disch) only [read_extend, read_write_disj]
    unfold d6Args
    mem_simp
  have e := selInput (q := q) (sel := 0x1a926dff) (by decide) (by decide) w2 len (by omega) (by omega) (by omega)
  have e' : askInput m3 (Nat.toB256 (128 + f)) =
      toU8 (be 4 0x1a926dff) ++ ((d6Args s M f L root seed idx digest ptr).read (128 + f + 36) (192 + L + pad L)).1 := by
    rw [← hm3]; exact e
  rw [e', show 128 + f + 36 = 36 + (128 + f) by omega, read_d6]
  unfold d6Args d6Input
  simp (disch := mem_disch) only [read_extend, read_write_disj, read_write_word, d6_read_pad]
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _), toBytes_toB256]

/-- Built-in WOTS D6 accepted: the owner's tests held (height 1 to 64, index below
`2^height`, `1240 + 24·height` proof bytes, a 128-bit seed, a nonzero root with its
low 64 bits zero, the key equal to the hash of tag, root and seed), and the pinned
verifier, called with `computeRoot(params, seed, index, digest, proof[64:])`, answered
a first word equal to the root. -/
structure D6Asked (s : Sevm) (b : Devm) (dep key digest idx height ptr len : B256) : Prop where
  depth : 0 < height.toNat % 256 ∧ height.toNat % 256 ≤ 64
  index : idx.toNat % 2^64 < 2^(height.toNat % 256)
  length : len = Nat.toB256 (64 + (height.toNat % 256 * 24 + 1176))
  seed : (Sevm.dataWord s (Nat.toB256 32 + ptr)).toNat < 2^128
  root : Sevm.dataWord s (Nat.toB256 0 + ptr) ≠ Nat.toB256 0
  aligned : (Sevm.dataWord s (Nat.toB256 0 + ptr)).toNat % 2^64 = 0
  key : Nat.toB256 (kec (toU8 (be 32 64775454037717617619708075250042146399143719883093989842096398604732096051073) ++
    ((Sevm.dataWord s (Nat.toB256 0 + ptr)).toBytes ++
    (Sevm.dataWord s (Nat.toB256 32 + ptr) &&& Nat.toB256 340282366920938463463374607431768211455).toBytes))) = key
  asked : Asked s b dep (d6Input s (Sevm.dataWord s (Nat.toB256 32 + ptr)) idx digest ptr
    (height.toNat % 256 * 24 + 1176)) (Sevm.dataWord s (Nat.toB256 0 + ptr)) (Nat.toB256 0)

theorem shr_zero {x : B256} {k : Nat} (h : x >>> k = Nat.toB256 0) : x.toNat < 2^k := by
  conv at h => lhs; rw [← toB256_toNat x]
  rw [shr_eq] at h
  have e := congrArg B256.toNat h
  have lt := B256.toNat_lt x
  rw [toNat_toB256', toNat_toB256', Nat.mod_eq_of_lt lt] at e
  have le : x.toNat / 2^k ≤ x.toNat := Nat.div_le_self _ _
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at e
  by_contra c
  have := Nat.div_pos (Nat.le_of_not_lt c) (Nat.two_pow_pos k)
  omega

theorem high_zero {x : B256}
    (h : x = x &&& Nat.toB256 115792089237316195423570985008687907853269984665640564039439137263839420088320) :
    x.toNat % 2^64 = 0 := by
  have e := congrArg B256.toNat h
  conv at e => rhs; rw [← toB256_toNat x]
  have lt := B256.toNat_lt x
  rw [and_eq, toNat_toB256', Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (by decide : 115792089237316195423570985008687907853269984665640564039439137263839420088320 < 2^256),
    show (115792089237316195423570985008687907853269984665640564039439137263839420088320 : Nat) =
      (2^192-1)*2^64 by decide, and_mask] at e
  have := Nat.mod_lt (x.toNat / 2^64 % 2^192 * 2^64) (by decide : 0 < 2^256)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- Code 3 of `checkBuiltin`, from the test of the height on. -/
theorem d6Check {q f n : Nat} {v len ptr height idx digest key code : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (askSpace + n)) (hq0 : 128 ≤ q) (hq : q + 192 ≤ f)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: v :: len :: ptr :: height :: idx :: digest :: key ::
      code :: tag :: S) M G) t_3247_c141 (.done (.returned d)))
    (ok : Good d) :
    D6Asked s b (mword M (q + 64)) key digest idx height ptr len ∧
      d.getStor = b.getStor ∧ (∀ x, (b.getCode x).toList ≠ [] → d.getCode x = b.getCode x) ∧
      ∃ g, Room d.memory g n ∧ f ≤ g ∧ Keeps M d.memory f := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  have hi' := hi
  unfold askSpace at hi'
  have p := run
  ow at p
  obrto p with i1
  · ow at p
    obrto p with i2
    · ow at p
      obrto p with i3
      · ow at p
        obtain ⟨_,_,e,p⟩ := enter (k := 151) (by decide) rfl p
        obtain ⟨_,rfl⟩ := mulRun e
        ow at p
        simp only [List.set] at p
        obtain ⟨_,_,e,p⟩ := enter (k := 149) (by decide) rfl p
        obtain ⟨_,rfl⟩ := plusRun e
        ow at p
        otrue p with i4 using ok
        onorm at i1 i2 i3 i4
        rw [low8] at i1 i3 i4
        rw [low8'] at i2
        rw [low64] at i3
        have hlen := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero i4))
        rw [mul_eq, add_eq] at hlen
        have hH := Nat.mod_lt height.toNat (by decide : 256 > 0)
        have h64 := gt_zero i2
        simp only [toNat_toB256', Nat.reducePow] at h64
        obtain ⟨L,hL⟩ : ∃ L, L = height.toNat % 256 * 24 + 1176 := ⟨_,rfl⟩
        have hLb : L ≤ 2712 := by omega
        rw [show height.toNat % 256 * 24 + 1240 = 64 + L by omega] at hlen
        subst hlen
        ow at p
        obtain ⟨_,_,e,p⟩ := enter (k := 147) (by decide) rfl p
        obtain ⟨s1,s2,_,rfl⟩ := sliceRun e
        ow at p
        onorm at p s2
        simp only [List.set] at p
        obtain ⟨_,_,e,p⟩ := enter (k := 148) (by decide) rfl p
        obtain ⟨_,rfl⟩ := wordRun (by onorm) e
        ow at p
        obtain ⟨_,_,e,p⟩ := enter (k := 147) (by decide) rfl p
        obtain ⟨s3,s4,_,rfl⟩ := sliceRun e
        ow at p
        onorm at p s4
        simp only [List.set] at p
        obtain ⟨_,_,e,p⟩ := enter (k := 148) (by decide) rfl p
        obtain ⟨_,rfl⟩ := wordRun (by onorm) e
        ow at p
        obrto p with i5
        · ow at p
          obrto p with i6
          · ow at p
            obrto p with i7
            · ow at p
              onorm at p
              simp only [read_snd, fp] at p
              onorm at p
              mem_simp at p
              okec at p
              ow at p
              onorm at p
              try mem_simp at p
              simp only [fp] at p
              onorm at p
              have hf : f + 6000 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
                have := hi; unfold askSpace at this; simp only [Nat.reducePow] at this; omega
              have e96 : Nat.toB256 (115792089237316195423570985008687907853269984665640564039457584007913129639936 + (115792089237316195423570985008687907853269984665640564039457584007913129639936 + (128 + f) - f) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 - 32) = Nat.toB256 96 := by
                rw [← toB256_mod]; congr 1; simp only [Nat.reducePow]; omega
              simp only [e96] at p
              mem_simp at p
              try onorm at p
              simp only [read_96] at p
              mem_simp at p
              have z1 : 32 + f + 32 - (f + 64) = 0 := by omega
              have z2 : 32 + f + 64 - (f + 96) = 0 := by omega
              simp only [z1, z2, sliceD_whole _ (toBytes_length _)] at p
              obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
              ow at p
              otrue p with i8 using ok
              ow at p
              obtain ⟨_,_,e,p⟩ := enter (k := 147) (by decide) rfl p
              obtain ⟨s5,s6,_,rfl⟩ := sliceRun e
              ow at p
              simp only [read_snd, List.set] at p
              mem_simp at p
              try onorm at p
              simp only [Nat.add_sub_cancel_left] at p
              obtain ⟨_,_,e,p⟩ := enter (k := 158) (by decide) rfl p
              obtain ⟨_,rfl⟩ := d6Encoded e
              ow at p
              simp only [d6Image, bytesImage, bytesEnd] at p
              onorm at p
              mem_simp at p
              try onorm at p
              mem_simp at p
              try onorm at p
              have rw32 := round_nat L (by omega)
              simp only [rw32] at p
              have elen : Nat.toB256 (115792089237316195423570985008687907853269984665640564039457584007913129639936 + (36 + (128 + f) + 160 + (L + pad L) + 32) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 - (128 + f) +
                  115792089237316195423570985008687907853269984665640564039457584007913129639904) = Nat.toB256 (4 + (192 + L + pad L)) := by
                have pl : pad L < 32 := by unfold pad; omega
                rw [Nat.mod_eq_of_lt (by omega : 36 + (128 + f) + 160 + (L + pad L) + 32 < 115792089237316195423570985008687907853269984665640564039457584007913129639936)]
                apply toB256_congr
                simp only [Nat.reducePow]
                omega
              simp only [elen] at p
              obtain ⟨m3,hm3,p⟩ := freshMem p
              obtain ⟨w3,room3,keep3,input⟩ := d6Memory (q := q) (n := n) wf lo hi hLb hm3
              simp only [List.set] at p
              obtain ⟨_,_,e,p⟩ := enter (k := 155) (by decide) rfl p
              obtain ⟨w,st,stor,codes,scr,yes⟩ := askRun fork w3 e
              rw [St.self st rfl] at p
              ow at p
              obtain ⟨g,eq⟩ := ric_ret p
              cases eq
              have yes := yes (ok.ne (St.stack ..))
              rw [input] at yes
              mem_simp at yes
              onorm at i5 i6 i7 i8
              have hH0 : height.toNat % 256 ≠ 0 := fun h => (eqCheck_eq_zero i1) (by rw [h])
              have i3' := flagZero i3
              rw [toNat_toB256', Nat.mod_eq_of_lt (by omega : height.toNat % 256 < 2^256)] at i3'
              have hidx := shr_zero i3'
              rw [toNat_toB256', Nat.mod_eq_of_lt (by omega : idx.toNat % 2^64 < 2^256)] at hidx
              have hseed := shr_zero (flagZero i5)
              have hroot := eqCheck_eq_zero i6
              have hal := high_zero (eqCheck_ne_zero (eqCheck_eq_zero i7))
              have hkey := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero i8))
              subst hL
              exact ⟨⟨⟨by omega,by omega⟩,hidx,rfl,hseed,hroot,hal,hkey,yes⟩,stor,codes,_,scr.room room3,by omega,
                keep3.thenKeep scr.keeps le_rfl⟩
            · ow at p
              otrue p with k using ok
              exact absurd (eqCheck_ne_zero k) i7
          · ow at p
            obrto p with j
            · exact absurd j i6
            · ow at p
              otrue p with k using ok
              exact absurd (eqCheck_ne_zero k) i6
        · ow at p
          obrto p with j
          · exact absurd j i5
          · ow at p
            obrto p with j'
            · exact absurd j' i5
            · ow at p
              otrue p with k using ok
              exact absurd (eqCheck_ne_zero k) i5
      · ow at p
        otrue p with k using ok
        exact absurd (eqCheck_ne_zero k) i3
    · ow at p
      obrto p with j
      · exact absurd j i2
      · ow at p
        otrue p with k using ok
        exact absurd (eqCheck_ne_zero k) i2
  · ow at p
    obrto p with j
    · exact absurd j i1
    · ow at p
      obrto p with j'
      · exact absurd j' i1
      · ow at p
        otrue p with k using ok
        exact absurd (eqCheck_ne_zero k) i1

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.d6Check
