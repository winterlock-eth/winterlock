import FlatV.BuiltinAsk

/-! Built-in leanSPHINCS-f (code 1) in `Profiles.checkBuiltin`: the adapter's tests
(index 0, height 0, exactly 4,660 proof bytes), then one call straight to the pinned
verifier with `key || digest || proof`, answered by exactly the word one. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- Memory a built-in check may allocate after its profile: the largest request
(the original leanSPHINCS ABI call with 5,684 proof bytes) and its trailing zero word. -/
def askSpace := 6000

/-- A branch whose other side returns `false` to a caller that needs `Good`. -/
macro "otrue " h:ident " with " hc:ident " using " ok:ident : tactic =>
  `(tactic| (rcases ric_branch $h with ⟨$hc, _, $h⟩ | ⟨$hc, _, $h⟩
             · ow at $h:ident
               obtain ⟨_, $h:ident⟩ := ric_jump (by decide) rfl $h
               ow at $h:ident
               obtain ⟨_, eq⟩ := ric_ret $h
               cases eq
               exact (Good.ne $ok (St.stack ..) rfl).elim))

/-- `abi.encodePacked(key, digest, proof)` (entry 154). -/
def packedImage (s : Sevm) (m : Mem) (pos len ptr digest key : B256) : Mem :=
  (((m.write pos.toNat key.toBytes).write (pos + Nat.toB256 32).toNat digest.toBytes).write
    (pos + Nat.toB256 64).toNat (s.data.sliceD ptr.toNat len.toNat 0)).write
    (Nat.toB256 64 + (len + pos)).toNat (Nat.toB256 0).toBytes

theorem packedEncoded {pos len ptr digest key : B256}
    (run : SFunc.Run prog s (St b (pos :: len :: ptr :: digest :: key :: tag :: S) M G) t_4bc4_c154
      (.returned d)) :
    ∃ g, d = St b ((Nat.toB256 64 + (len + pos)) :: S) (packedImage s M pos len ptr digest key) g := by
  have p := run.cut
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  cases eq
  exact ⟨g,rfl⟩

theorem answered_state {a : Devm} {t : Adr} {input out : Bytes} (h : a.state = b.state)
    (yes : StaticAnswered s a t input out) : StaticAnswered s b t input out := by
  obtain ⟨parent,child,xl,dp,na,code,gas,ps,deleg,rest⟩ := yes
  have gc (x : Adr) : a.getCode x = b.getCode x := by
    unfold Devm.getCode Devm.getAcct
    rw [h]
  refine ⟨parent,child,xl,dp,na,code,gas,ps.trans h,?_,rest⟩
  simpa only [gc] using deleg

theorem Asked.state {a : Devm} {v : B256} {input : Bytes} {e x : B256} (h : a.state = b.state)
    (yes : Asked s a v input e x) : Asked s b v input e x := by
  obtain ⟨out,ans,len,word,ex⟩ := yes
  exact ⟨out,answered_state h ans,len,word,ex⟩

/-- A whole list as its own slice (as `Blanc.sliceD_self`, whose module the build does not include). -/
theorem sliceD_whole (p : Bytes) {m : Nat} (h : p.length = m) : p.sliceD 0 m 0 = p := by
  subst h
  unfold List.sliceD
  rw [List.drop_zero, List.takeD_eq_take _ (Nat.le_refl _), List.take_length]

theorem flagZero {x : B256} (h : (x =? Nat.toB256 0) =? Nat.toB256 0 = Nat.toB256 0) : x = Nat.toB256 0 :=
  eqCheck_ne_zero (eqCheck_eq_zero h)

theorem low64_zero {x : B256} (h : x &&& Nat.toB256 18446744073709551615 = Nat.toB256 0) :
    x.toNat % 2^64 = 0 := by
  rw [← toB256_toNat x, and_eq] at h
  have e := congrArg B256.toNat h
  have lt := B256.toNat_lt x
  simp only [toNat_toB256', Nat.reducePow, Nat.reduceMod] at e lt
  rw [Nat.mod_eq_of_lt lt, and_64, Nat.mod_eq_of_lt (by omega)] at e
  exact e

theorem low8_zero {x : B256} (h : x &&& Nat.toB256 255 = Nat.toB256 0) : x.toNat % 256 = 0 := by
  rw [← toB256_toNat x, and_eq] at h
  have e := congrArg B256.toNat h
  have lt := B256.toNat_lt x
  simp only [toNat_toB256', Nat.reducePow, Nat.reduceMod] at e lt
  rw [Nat.mod_eq_of_lt lt, and_8, Nat.mod_eq_of_lt (by omega)] at e
  exact e

/-- Built-in leanSPHINCS-f accepted: the adapter's tests held, and the pinned
verifier, called with `key || digest || proof`, answered exactly the word one. -/
structure LsfAsked (s : Sevm) (b : Devm) (dep key digest idx height ptr len : B256) : Prop where
  index : idx.toNat % 2^64 = 0
  height : height.toNat % 256 = 0
  length : len = Nat.toB256 4660
  asked : Asked s b dep (key.toBytes ++ (digest.toBytes ++ s.data.sliceD ptr.toNat 4660 0)) (Nat.toB256 1)
    (Nat.toB256 1)

private theorem lsfMemory {m2 : Mem} {q f n : Nat} {key digest ptr : B256} (wf : Mem.Wf M)
    (_fp : (M.read 64 32).1.toB256 = Nat.toB256 f) (lo : 128 ≤ f) (hi : f + (askSpace + n) < 2^256)
    (hm2 : ((((((((M.extend (64 + q) 32).extend 64 32).write (32 + f) key.toBytes).write (32 + f + 32)
      digest.toBytes).write (32 + f + 64) (List.sliceD s.data ptr.toNat 4660 0)).write (64 + (4660 + (32 + f)))
      (Nat.toB256 0).toBytes).extend 64 32).write f (Nat.toB256 (2^256 + (64 + (4660 + (32 + f))) - f +
      (2^256 - 32))).toBytes).write 64 (Nat.toB256 (64 + (4660 + (32 + f)))).toBytes = m2) :
    Mem.Wf m2 ∧ Room m2 (64 + (4660 + (32 + f))) n ∧ Keeps M m2 f ∧
      askInput m2 (Nat.toB256 f) = key.toBytes ++ (digest.toBytes ++ s.data.sliceD ptr.toNat 4660 0) := by
  unfold askSpace at hi
  have w2 : Mem.Wf m2 := by rw [← hm2]; mem_disch
  have len : (m2.read f 32).1.toB256.toNat = 4724 := by
    rw [← hm2]
    mem_simp
    rw [toNat_toB256']
    simp only [Nat.reducePow] at hi ⊢
    omega
  refine ⟨w2,⟨w2,by rw [← hm2]; mem_simp,by omega,by omega⟩,?_,?_⟩
  · intro i l u
    rw [← hm2]
    unfold mword
    mem_simp
  have a : (Nat.toB256 f + Nat.toB256 32).toNat = 32 + f := by
    simp only [B256.toNat_add_mod, toNat_toB256', Nat.reducePow, Nat.reduceMod] at hi ⊢
    omega
  unfold askInput
  rw [toNat_toB256' f, Nat.mod_eq_of_lt (by omega), len, a, show 4724 = 4660 + 64 from rfl, read_kds, ← hm2]
  mem_simp
  simp only [Nat.sub_self, sliceD_whole _ (toBytes_length _)]

/-- Code 1 of `checkBuiltin`, from the test of the index on: `index != 0 || height != 0 ||
proof.length != 4660` returns false, otherwise `_ask(dependency, key || digest || proof, 1, exact)`. -/
theorem lsfCheck {q f n : Nat} {v len ptr height idx digest key code : B256}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (askSpace + n)) (hq : q + 192 ≤ f)
    (run : SFunc.RunCut prog s [] (St b (Nat.toB256 q :: v :: len :: ptr :: height :: idx :: digest :: key ::
      code :: tag :: S) M G) t_30b3_c141 (.done (.returned d)))
    (ok : Good d) :
    LsfAsked s b (mword M (q + 64)) key digest idx height ptr len ∧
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
      simp only [read_snd, read_extend, fp, List.set] at p
      onorm at p
      obtain ⟨_,_,e,p⟩ := enter (k := 154) (by decide) rfl p
      obtain ⟨_,rfl⟩ := packedEncoded e
      ow at p
      simp only [packedImage] at p
      onorm at p
      mem_simp at p
      simp only [fp] at p
      onorm at p
      obtain ⟨m2,hm2,p⟩ := freshMem p
      obtain ⟨w2,room2,keep2,input⟩ := lsfMemory wf fp lo hi hm2
      simp only [List.set] at p
      obtain ⟨_,_,e,p⟩ := enter (k := 155) (by decide) rfl p
      obtain ⟨w,st,stor,codes,scr,yes⟩ := askRun fork w2 e
      rw [St.self st rfl] at p
      ow at p
      obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
      ow at p
      obtain ⟨g,eq⟩ := ric_ret p
      cases eq
      onorm at i1 i2
      have yes := yes (ok.ne (St.stack ..))
      rw [input, Nat.add_comm 64 q] at yes
      refine ⟨⟨low64_zero (flagZero i1),low8_zero (flagZero i2),rfl,yes⟩,stor,codes,_,scr.room room2,by omega,
        keep2.thenKeep scr.keeps le_rfl⟩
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
#print axioms Blanc.Lift.FlatSafeOwner.lsfCheck
