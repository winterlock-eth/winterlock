import FlatV.BuiltinLsf
import FlatV.AbiSelector

/-! Built-in original leanSPHINCS (code 2) in `Profiles.checkBuiltin`: the adapter's tests
(index 0, height 0, exactly 5,684 proof bytes), then one ABI call straight to the pinned
verifier, `verify(key << 128, key & ~(2^128-1), digest, proof)` with selector 0x2bf6eda8,
answered by a first word one (at least 32 bytes, as the Solidity decoder accepts). -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- The words of `abi.encode(w0, w1, digest, proof)` laid down by entry 156. -/
def originalImage (s : Sevm) (m : Mem) (pos w0 w1 digest ptr len : B256) : Mem :=
  bytesImage s ((((m.write pos.toNat w0.toBytes).write (pos + Nat.toB256 32).toNat w1.toBytes).write
    (pos + Nat.toB256 64).toNat digest.toBytes).write (pos + Nat.toB256 96).toNat (Nat.toB256 128).toBytes)
    (pos + Nat.toB256 128) ptr len

theorem originalEncoded {pos len ptr digest w1 w0 : B256}
    (run : SFunc.Run prog s (St b (pos :: len :: ptr :: digest :: w1 :: w0 :: tag :: S) M G) t_4be4_c156
      (.returned d)) :
    ∃ g, d = St b (bytesEnd (pos + Nat.toB256 128) len :: S) (originalImage s M pos w0 w1 digest ptr len) g := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 204) (by decide) rfl p
  obtain ⟨_,rfl⟩ := bytesEncoded e
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

/-- An ABI call laid out from `f+36` with its length word at `f`: once the compiler merges the
selector into the word at `f+32`, `_ask` sends the selector and the `k` encoded bytes. -/
theorem selInput {m2 : Mem} {f k q sel : Nat} (hs : (toU8 (be 4 sel)).toNat = sel) (hb : sel * 2^224 < 2^256)
    (w2 : Mem.Wf m2) (len : (m2.read f 32).1.toB256.toNat = 4 + k) (big : 28 ≤ k) (lo : 128 ≤ f)
    (fb : f + 64 < 2^256) :
    askInput (((m2.extend (f+32) 32).write (f+32) (selWord sel (m2.read (f+32) 32).1).toBytes).extend
      (q+64) 32) (Nat.toB256 f) = toU8 (be 4 sel) ++ (m2.read (f+36) k).1 := by
  have r := selWord_read hs hb (wf_read w2 (f+32) 32) (f+32) (k-28)
  simp only [read_snd, read_extend] at r
  have a : (Nat.toB256 f + Nat.toB256 32).toNat = f + 32 := by
    simp only [B256.toNat_add_mod, toNat_toB256', Nat.reducePow, Nat.reduceMod] at fb ⊢
    omega
  unfold askInput
  rw [toNat_toB256' f, Nat.mod_eq_of_lt (by omega), a]
  simp (disch := mem_disch) only [read_snd, read_extend, read_write_disj, len]
  rw [show 4 + k = 32 + (k - 28) by omega, r, show f + 32 + 4 = f + 36 by omega,
    show 28 + (k - 28) = k by omega]

/-- The memory once entry 156 has encoded the arguments at `f+36` and the length word and
the free pointer are written (5,684 proof bytes). -/
def originalArgs (s : Sevm) (M : Mem) (f : Nat) (key digest ptr : B256) : Mem :=
  ((((((((((M.extend 64 32).write (36 + f) (key <<< 128).toBytes).write (36 + f + 32)
    (~~~Nat.toB256 340282366920938463463374607431768211455 &&& key).toBytes).write (36 + f + 64)
    digest.toBytes).write (36 + f + 96) (Nat.toB256 128).toBytes).write (36 + f + 128)
    (Nat.toB256 5684).toBytes).write (36 + f + 128 + 32) (List.sliceD s.data ptr.toNat 5684 0)).write
    (36 + f + 128 + 5684 + 32) (Nat.toB256 0).toBytes).extend 64 32).write f
    (Nat.toB256 (2^256 + (36 + f + 128 + 5696 + 32) - f + (2^256 - 32))).toBytes).write 64
    (Nat.toB256 (36 + f + 128 + 5696 + 32)).toBytes

/-- `abi.encodeWithSelector(0x2bf6eda8, key << 128, key & ~(2^128-1), digest, proof)` for a
5,684-byte proof. -/
def originalInput (s : Sevm) (key digest ptr : B256) : Bytes :=
  toU8 (be 4 0x2bf6eda8) ++ ((key <<< 128).toBytes ++
    ((~~~Nat.toB256 340282366920938463463374607431768211455 &&& key).toBytes ++
    (digest.toBytes ++ ((Nat.toB256 128).toBytes ++ ((Nat.toB256 5684).toBytes ++
    (s.data.sliceD ptr.toNat 5684 0 ++ List.replicate 12 0))))))

theorem read_original (m : Mem) (g : Nat) : (m.read g 5856).1 = (m.read g 32).1 ++ ((m.read (g + 32) 32).1 ++
    ((m.read (g + 64) 32).1 ++ ((m.read (g + 96) 32).1 ++ ((m.read (g + 128) 32).1 ++
    ((m.read (g + 128 + 32) 5684).1 ++ (m.read (g + 128 + 5684 + 32) 12).1))))) := by
  rw [show 5856 = 32 + (32 + (32 + (32 + (32 + (5684 + 12))))) from rfl, read_split, read_split, read_split,
    read_split, read_split, read_split]

theorem originalMemory {m3 : Mem} {q f n : Nat} {key digest ptr : B256} (wf : Mem.Wf M)
    (fp : (M.read 64 32).1.toB256 = Nat.toB256 f) (lo : 128 ≤ f) (hi : f + (askSpace + n) < 2^256)
    (hm3 : (((originalArgs s M f key digest ptr).extend (f + 32) 32).write (f + 32)
      (selWord 0x2bf6eda8 ((originalArgs s M f key digest ptr).read (f + 32) 32).1).toBytes).extend (q + 64) 32 = m3) :
    Mem.Wf m3 ∧ Room m3 (36 + f + 128 + 5696 + 32) n ∧ Keeps M m3 f ∧
      askInput m3 (Nat.toB256 f) = originalInput s key digest ptr := by
  unfold askSpace at hi
  have w2 : Mem.Wf (originalArgs s M f key digest ptr) := by unfold originalArgs; mem_disch
  have w3 : Mem.Wf m3 := by rw [← hm3]; mem_disch
  have len : ((originalArgs s M f key digest ptr).read f 32).1.toB256.toNat = 4 + 5856 := by
    unfold originalArgs
    mem_simp
    rw [toNat_toB256']
    simp only [Nat.reducePow] at hi ⊢
    omega
  refine ⟨w3,⟨w3,?_,by omega,by omega⟩,?_,?_⟩
  · rw [← hm3]
    simp (disch := mem_disch) only [read_snd, read_extend, read_write_disj]
    unfold originalArgs
    mem_simp
  · intro i l u
    rw [← hm3]
    unfold mword
    simp (disch := mem_disch) only [read_snd, read_extend, read_write_disj]
    unfold originalArgs
    mem_simp
  have e := selInput (q := q) (sel := 0x2bf6eda8) (by decide) (by decide) w2 len (by omega) lo (by omega)
  have e' : askInput m3 (Nat.toB256 f) =
      toU8 (be 4 0x2bf6eda8) ++ ((originalArgs s M f key digest ptr).read (f + 36) 5856).1 := by
    rw [← hm3]; exact e
  rw [e', Nat.add_comm f 36, read_original]
  unfold originalArgs originalInput
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _)]
  rfl

/-- Built-in original leanSPHINCS accepted: the adapter's tests held, and the pinned verifier,
called with the ABI-encoded arguments, answered a first word one. -/
structure OriginalAsked (s : Sevm) (b : Devm) (dep key digest idx height ptr len : B256) : Prop where
  index : idx.toNat % 2^64 = 0
  height : height.toNat % 256 = 0
  length : len = Nat.toB256 5684
  asked : Asked s b dep (originalInput s key digest ptr) (Nat.toB256 1) (Nat.toB256 0)

/-- Code 2 of `checkBuiltin`, from the test of the index on. -/
theorem originalCheck {q f n : Nat} {v len ptr height idx digest key code : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (askSpace + n)) (hq0 : 128 ≤ q) (hq : q + 192 ≤ f)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: v :: len :: ptr :: height :: idx :: digest :: key ::
      code :: tag :: S) M G) t_3150_c141 (.done (.returned d)))
    (ok : Good d) :
    OriginalAsked s b (mword M (q + 64)) key digest idx height ptr len ∧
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
      otrue p with i3 using ok
      have hlen := eqCheck_ne_zero (eqCheck_eq_zero (eqCheck_ne_zero i3))
      subst hlen
      ow at p
      onorm at p
      simp only [read_snd, fp, List.set] at p
      onorm at p
      obtain ⟨_,_,e,p⟩ := enter (k := 156) (by decide) rfl p
      obtain ⟨_,rfl⟩ := originalEncoded e
      ow at p
      simp only [originalImage, bytesImage, bytesEnd] at p
      onorm at p
      mem_simp at p
      simp only [fp] at p
      onorm at p
      obtain ⟨m3,hm3,p⟩ := freshMem p
      obtain ⟨w3,room3,keep3,input⟩ := originalMemory wf fp lo hi hm3
      simp only [List.set] at p
      obtain ⟨_,_,e,p⟩ := enter (k := 155) (by decide) rfl p
      obtain ⟨w,st,stor,codes,scr,yes⟩ := askRun fork w3 e
      rw [St.self st rfl] at p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨g,eq⟩ := ric_ret p
      cases eq
      onorm at i1 i2
      have yes := yes (ok.ne (St.stack ..))
      rw [input] at yes
      mem_simp at yes
      exact ⟨⟨low64_zero (flagZero i1),low8_zero (flagZero i2),rfl,yes⟩,stor,codes,_,scr.room room3,by omega,
        keep3.thenKeep scr.keeps le_rfl⟩
    · ow at p
      otrue p with k using ok
      exact absurd (eqCheck_ne_zero k) i2
  · ow at p
    obrto p with j
    · exact absurd j i1
    · ow at p
      otrue p with k using ok
      exact absurd (eqCheck_ne_zero k) i1

end Blanc.Lift.FlatSafeOwner
#print axioms Blanc.Lift.FlatSafeOwner.originalCheck
