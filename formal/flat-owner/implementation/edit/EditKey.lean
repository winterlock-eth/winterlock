import FlatV.EditPack
import FlatV.RetireStores

/-! `_store(row, k, stamp, e, epoch)` (entry 202, joined at entry 75): the five words of
`rows[row]` with the built-in code of the key's profile, and `_rootWritten` for row 0. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

/-- `rows[target]` after the five stores of `_store`. -/
structure RowWords (s : Sevm) (b v : Devm) (target : Nat) (fields : Nat → Nat) (stamp e epoch : Nat) : Prop where
  row : loadData (sto v s.currentTarget) (mapSlot target 3) =
    ⟨fields 0, fields 32, fields 64, fields 96, fields 128, fields 160, stamp, e, epoch⟩
  other : ∀ j, (∀ i, i < 5 → j % 2^256 ≠ (mapSlot target 3 + i) % 2^256) →
    sto v s.currentTarget j = sto b s.currentTarget j

/-- `_rootWritten = true` (bit 128 of slot 0) after a write of row 0. -/
structure RootMark (s : Sevm) (v u : Devm) (target : Nat) : Prop where
  slot0 : sto u s.currentTarget 0 = if target = 0 then
    2^136 * (sto v s.currentTarget 0 / 2^136) + (2^128 * 1 + sto v s.currentTarget 0 % 2^128)
    else sto v s.currentTarget 0
  other : ∀ j, j % 2^256 ≠ 0 → sto u s.currentTarget j = sto v s.currentTarget j

theorem rowWordsFive {target K W2 W3 pv code stamp e epoch : Nat} {fields : Nat → Nat}
    (hK : mapSlot target 3 = K) (_hKl : K < 2^256) (bounds : ∀ j, fields j < 2^256) (fits : Widths fields)
    (hs : stamp < 2^256) (he : e < 2^64) (hep : epoch < 2^64)
    (hcode : code = Flat.Storage.builtinCode (fields 0)) (hpv : pv = if code = 0 then fields 0 else 0)
    (hW2 : W2 = 2^248 * (sto b s.currentTarget (K+2) / 2^248) + (2^240 * code + (2^232 * fields 160 +
      (2^224 * fields 128 + (2^160 * fields 96 + fields 64)))))
    (hW3 : W3 = 2^128 * (sto b s.currentTarget (K+3) / 2^128) + (2^64 * epoch + e)) :
    RowWords s b (afterSstore s (afterSstore s (afterSload s (afterSstore s (afterSload s (afterSstore s
      (afterSstore s b (Nat.toB256 K) (Nat.toB256 (fields 32))) (Nat.toB256 (K + 1)) (Nat.toB256 stamp))
      (Nat.toB256 (K + 2))) (Nat.toB256 (K + 2)) (Nat.toB256 W2)) (Nat.toB256 (K + 3))) (Nat.toB256 (K + 3))
      (Nat.toB256 W3)) (Nat.toB256 (K + 4)) (Nat.toB256 pv)) target fields stamp e epoch := by
  have hk : code < 4 := hcode ▸ Flat.Storage.builtinCode_lt _
  have o2 := sto_lt b s.currentTarget (K+2)
  have o3 := sto_lt b s.currentTarget (K+3)
  have f2 := fits.account
  have f3 := fits.first
  have f4 := fits.depth
  have f5 := fits.mask
  have b0 := bounds 0
  have b1 := bounds 32
  have w2l : W2 < 2^256 := by omega
  have w3l : W3 < 2^256 := by omega
  have pvl : pv < 2^256 := by split at hpv <;> omega
  have d : ∀ i j, i < 5 → j < 5 → i ≠ j → (K + i) % 2^256 ≠ (K + j) % 2^256 := by
    intro i j hi hj ne
    omega
  constructor
  · rw [hK]
    have e0 := d 0 1 (by decide) (by decide) (by decide)
    have e02 := d 0 2 (by decide) (by decide) (by decide)
    have e03 := d 0 3 (by decide) (by decide) (by decide)
    have e04 := d 0 4 (by decide) (by decide) (by decide)
    have e12 := d 1 2 (by decide) (by decide) (by decide)
    have e13 := d 1 3 (by decide) (by decide) (by decide)
    have e14 := d 1 4 (by decide) (by decide) (by decide)
    have e23 := d 2 3 (by decide) (by decide) (by decide)
    have e24 := d 2 4 (by decide) (by decide) (by decide)
    have e34 := d 3 4 (by decide) (by decide) (by decide)
    simp only [Nat.add_zero] at e0 e02 e03 e04
    unfold loadData
    simp only [sto_afterSstore, sto_afterSload, e0, e02, e03, e04, e12, e13, e14, e23, e24, e34,
      ↓reduceIte, Nat.mod_eq_of_lt w2l, Nat.mod_eq_of_lt w3l,
      Nat.mod_eq_of_lt pvl, Nat.mod_eq_of_lt b1, Nat.mod_eq_of_lt hs]
    have c1 : W2 / 2^240 % 256 = code := by omega
    have c2 : W2 % 2^160 = fields 64 := by omega
    have c3 : W2 / 2^160 % 2^64 = fields 96 := by omega
    have c4 : W2 / 2^224 % 256 = fields 128 := by omega
    have c5 : W2 / 2^232 % 256 = fields 160 := by omega
    have c6 : W3 % 2^64 = e := by omega
    have c7 : W3 / 2^64 % 2^64 = epoch := by omega
    rw [c1, c2, c3, c4, c5, c6, c7]
    congr 1
    have rt := Flat.Storage.builtin_roundtrip (fields 0)
    rw [hpv]
    subst hcode
    by_cases h : Flat.Storage.builtinCode (fields 0) = 0 <;> simp only [h, ↓reduceIte] at rt ⊢
    all_goals exact rt
  · intro j hj
    have n0 := hj 0 (by decide)
    have n1 := hj 1 (by decide)
    have n2 := hj 2 (by decide)
    have n3 := hj 3 (by decide)
    have n4 := hj 4 (by decide)
    rw [hK] at n0 n1 n2 n3 n4
    simp only [Nat.add_zero] at n0
    simp only [sto_afterSstore, sto_afterSload, n0, n1, n2, n3, n4, ↓reduceIte]

private theorem rootTail {v : Devm} {mem : Mem} {g target code epoch e stamp ptr : Nat}
    (fork : CoveredFork s.benvStat.fork)
    (q : SFunc.RunCut prog s [] (St v (Nat.toB256 2268 ::
      Nat.toB256 (115792089237316195423570985008687907853269984665640564039457584007913129639936 - target) :: Nat.toB256 code ::
      Nat.toB256 epoch :: Nat.toB256 e :: Nat.toB256 stamp :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S)
      mem g) (t_3be0_c75.branch t_08dc_c75) (.done (.returned d))) (ht : target < 2^128) :
    ∃ u g', d = St u S mem g' ∧ RootMark s v u target ∧ u.logs = v.logs ∧ (∀ x, u.getCode x = v.getCode x) := by
  have hS := fork.shanghaiOnwards
  rcases ric_branch q with ⟨h,_,q⟩ | ⟨h,_,q⟩
  · ow at q
    obtain ⟨g',eq⟩ := ric_ret q
    try onorm at h
    have z : target = 0 := by
      simp only [Nat.reducePow] at ht
      omega
    subst z
    have pr := packRoot (sto_lt v s.currentTarget 0)
    simp only [Nat.reducePow] at pr
    onorm at eq
    simp only [pr] at eq
    cases eq
    refine ⟨_,g',rfl,⟨?_,?_⟩,?_,?_⟩
    · simp only [sto_afterSstore, ↓reduceIte, Nat.reducePow]
      have := sto_lt v s.currentTarget 0
      omega
    · intro j hj
      simp only [Nat.reducePow] at hj
      simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, hj, ↓reduceIte]
    · simp only [afterSstore_logs, afterSload_logs]
    · intro x
      simp only [afterSstore_getCode, afterSload_getCode]
  · ow at q
    obtain ⟨g',eq⟩ := ric_ret q
    try onorm at h
    cases eq
    have z : target ≠ 0 := by
      intro z
      subst z
      exact h rfl
    refine ⟨_,g',rfl,⟨?_,fun _ _ => rfl⟩,rfl,fun _ => rfl⟩
    simp only [z, ↓reduceIte]

private theorem storeJoin {target ptr stamp e epoch code pv : Nat} {fields : Nat → Nat} {mem : Mem}
    (fork : CoveredFork s.benvStat.fork) (lo : 128 ≤ f) (hi : f + 320 < 2^256) (wf : Mem.Wf mem)
    (w0 : mword mem f = Nat.toB256 (fields 32)) (w1 : mword mem (f+32) = Nat.toB256 stamp)
    (w2 : mword mem (f+64) = Nat.toB256 (fields 64)) (w3 : mword mem (f+96) = Nat.toB256 (fields 96))
    (w4 : mword mem (f+128) = Nat.toB256 (fields 128)) (w5 : mword mem (f+160) = Nat.toB256 (fields 160))
    (w6 : mword mem (f+192) = Nat.toB256 code) (w7 : mword mem (f+224) = Nat.toB256 e)
    (w8 : mword mem (f+256) = Nat.toB256 epoch) (ht : target < 2^128)
    (bounds : ∀ j, fields j < 2^256) (fits : Widths fields) (hs : stamp < 2^256) (he : e < 2^64)
    (hep : epoch < 2^64) (hcode : code = Flat.Storage.builtinCode (fields 0))
    (hpv : pv = if code = 0 then fields 0 else 0)
    (q : SFunc.RunCut prog s [] (St b (Nat.toB256 pv ::
      Nat.toB256 (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + f))))))))) :: Nat.toB256 f ::
      Nat.toB256 code :: Nat.toB256 epoch :: Nat.toB256 e :: Nat.toB256 stamp :: Nat.toB256 ptr ::
      Nat.toB256 target :: tag :: S) mem G) t_39e5_c75 (.done (.returned d))) :
    ∃ u v m g, d = St u S m g ∧ RowWords s b v target fields stamp e epoch ∧ RootMark s v u target ∧
      u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧ Mem.Wf m ∧
      mword m 64 = mword mem 64 ∧ Keeps mem m (f+288) := by
  have hS := fork.shanghaiOnwards
  unfold mword at w0 w1 w2 w3 w4 w5 w6 w7 w8
  have htm : target &&& 340282366920938463463374607431768211455 = target := by
    rw [and128, Nat.mod_eq_of_lt ht]
  ow at q
  onorm at q
  simp only [htm] at q
  okec at q
  have hslot : kec (toU8 (be 32 target) ++ toU8 (be 32 3)) = mapSlot target 3 := by
    simp only [mapSlot, ← toU8_append, kec_toU8]
  mnorm [hslot] at q
  ow at q
  mnorm [w0, w1, w2, w3, w4, w5, w6, w7, w8] at q
  have hk : code < 4 := hcode ▸ Flat.Storage.builtinCode_lt _
  have b0 := bounds 0
  have b1 := bounds 32
  have f2 := fits.account
  have f3 := fits.first
  have f4 := fits.depth
  have f5 := fits.mask
  have hK : mapSlot target 3 < 2^256 := Hk_lt _
  generalize hKdef : mapSlot target 3 = K at q hK
  simp only [Nat.reducePow] at f2 f3 f4 f5 he hep hs
  have r0 : code % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = code := Nat.mod_eq_of_lt (by omega)
  have r1 : fields 160 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = fields 160 := Nat.mod_eq_of_lt (by omega)
  have r2 : fields 128 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = fields 128 := Nat.mod_eq_of_lt (by omega)
  have r3 : fields 96 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = fields 96 := Nat.mod_eq_of_lt (by omega)
  have r4 : fields 64 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = fields 64 := Nat.mod_eq_of_lt (by omega)
  have m1 : code % 256 = code := Nat.mod_eq_of_lt (by omega)
  have m2 : 255 &&& fields 160 = fields 160 := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt (by omega)]
  have m3 : (255 &&& fields 128) * 26959946667150639794667015087019630673637144422540572481103610249216 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      fields 128 * 26959946667150639794667015087019630673637144422540572481103610249216 := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt (by omega : fields 128 < 2^8)]
    omega
  have m4 : 18446744073709551615 &&& fields 96 = fields 96 := by
    rw [mask64, Nat.mod_eq_of_lt (by omega)]
  have m5 : fields 64 % 1461501637330902918203684832716283019655932542976 = fields 64 := Nat.mod_eq_of_lt (by omega)
  have m6 : 18446744073709551615 &&& epoch = epoch := by
    rw [mask64, Nat.mod_eq_of_lt (by omega)]
  have m7 : 18446744073709551615 &&& e = e := by
    rw [mask64, Nat.mod_eq_of_lt (by omega)]
  have d10 : (K + 1) % 2^256 ≠ K % 2^256 := by omega
  have d20 : (K + 2) % 2^256 ≠ K % 2^256 := by omega
  have d21 : (K + 2) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d30 : (K + 3) % 2^256 ≠ K % 2^256 := by omega
  have d31 : (K + 3) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d32 : (K + 3) % 2^256 ≠ (K + 2) % 2^256 := by omega
  simp only [Nat.reducePow] at d10 d20 d21 d30 d31 d32
  simp only [r0, r1, r2, r3, r4] at q
  simp only [m1, m2, m3, m4, m5, m6, m7, sto_afterSstore, Nat.reducePow, d20, d21,
    ↓reduceIte] at q
  have pk := packRow (o := sto b s.currentTarget (K+2)) (sto_lt ..) f2 f3 f4 f5 (by omega : code < 2^8)
  have pc := packCounters (o := sto b s.currentTarget (K+3)) (sto_lt ..) he hep
  simp only [Nat.reducePow] at pk pc
  simp only [pk] at q
  simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, d30, d31, d32, ↓reduceIte] at q
  simp only [pc] at q
  obtain ⟨u,g',rfl,root,logs,code⟩ := rootTail fork q ht
  refine ⟨u,_,_,g',rfl,rowWordsFive hKdef hK bounds fits hs he hep hcode hpv rfl rfl,root,?_,?_,?_,?_,?_⟩
  · simp only [logs, afterSstore_logs, afterSload_logs]
  · intro x
    simp only [code, afterSstore_getCode, afterSload_getCode]
  · mem_disch
  · unfold mword
    mem_simp
  · intro i l u
    unfold mword
    mem_simp

theorem storeRun {target ptr stamp e epoch : Nat} {fields : Nat → Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (320+n)) (ht : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (hs : stamp < 2^256) (he : e < 2^64)
    (hep : epoch < 2^64)
    (run : SFunc.Run prog s (St b (Nat.toB256 epoch :: Nat.toB256 e :: Nat.toB256 stamp :: Nat.toB256 ptr ::
      Nat.toB256 target :: tag :: S) M G) t_3930_c202 (.returned d)) (bounds : ∀ j, fields j < 2^256) :
    ∃ u v m g, d = St u S m g ∧ RowWords s b v target fields stamp e epoch ∧ RootMark s v u target ∧
      u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧ Room m (f+320) n ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  have p := run.cut
  ow at p
  have id := key.id
  have k1 : (M.read (32+ptr) 32).1.toB256 = Nat.toB256 (fields 32) := by rw [Nat.add_comm]; exact key.material
  have k2 : (M.read (64+ptr) 32).1.toB256 = Nat.toB256 (fields 64) := by rw [Nat.add_comm]; exact key.account
  have k3 : (M.read (96+ptr) 32).1.toB256 = Nat.toB256 (fields 96) := by rw [Nat.add_comm]; exact key.first
  have k4 : (M.read (128+ptr) 32).1.toB256 = Nat.toB256 (fields 128) := by rw [Nat.add_comm]; exact key.depth
  have k5 : (M.read (160+ptr) 32).1.toB256 = Nat.toB256 (fields 160) := by rw [Nat.add_comm]; exact key.mask
  unfold mword at id
  mnorm [id] at p
  obtain ⟨_,_,c,p⟩ := enter (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun c
  clear c
  have hc := Flat.Storage.builtinCode_lt (fields 0 % 2^256)
  rw [Nat.mod_eq_of_lt (bounds 0)] at p hc
  generalize hC : Flat.Storage.builtinCode (fields 0) = code at p hc
  have hcode : 255 &&& code = code := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt (by omega)]
  have f2 := fits.account
  have f3 := fits.first
  have f4 := fits.depth
  have f5 := fits.mask
  have a2 : 1461501637330902918203684832716283019655932542975 &&& fields 64 = fields 64 := by
    rw [Nat.and_comm, and_160, Nat.mod_eq_of_lt f2]
  have a4 : 255 &&& fields 128 = fields 128 := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt f4]
  have a5 : 255 &&& fields 160 = fields 160 := by
    rw [Nat.and_comm, and_8, Nat.mod_eq_of_lt f5]
  ow at p
  mnorm [fp, k1, k2, k3, k4, k5, hcode, a2, a4, a5, mask64, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hep] at p
  rcases ric_branch p with ⟨h,_,q⟩ | ⟨h,_,q⟩
  · ow at q
    obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
    onorm at q h
    simp only [List.set] at q
    have hz : code ≠ 0 := by
      intro z
      subst z
      simp at h
    obtain ⟨u,v,m,g,rfl,rows,root,logs,cd,wf',fr,keep⟩ := storeJoin (pv := 0) fork lo (by omega) (by mem_disch)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      ht bounds fits hs he hep hC.symm (by simp [hz]) q
    refine ⟨u,v,m,g,rfl,rows,root,logs,cd,⟨wf',?_,by omega,by omega⟩,?_⟩
    · unfold mword at fr
      rw [fr]
      mem_simp
      congr 1
      omega
    · refine Keeps.thenKeep ?_ keep (by omega)
      intro i l u
      unfold mword
      mem_simp
  · walk 3 at q
    onorm at q h
    simp only [List.set] at q
    mem_simp at q
    simp only [id] at q
    have hz : code = 0 := by
      by_contra z
      simp [Ne.symm z] at h
    obtain ⟨u,v,m,g,rfl,rows,root,logs,cd,wf',fr,keep⟩ := storeJoin (pv := fields 0) fork lo (by omega)
      (by mem_disch)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      (by unfold mword; mem_simp) (by unfold mword; mem_simp) (by unfold mword; mem_simp)
      ht bounds fits hs he hep hC.symm (by simp [hz]) q
    refine ⟨u,v,m,g,rfl,rows,root,logs,cd,⟨wf',?_,by omega,by omega⟩,?_⟩
    · unfold mword at fr
      rw [fr]
      mem_simp
      congr 1
      omega
    · refine Keeps.thenKeep ?_ keep (by omega)
      intro i l u
      unfold mword
      mem_simp

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.storeRun
