import FlatV.EditChecks
import FlatV.EditEvents
import FlatV.EditDigestEncoding
import FlatV.EditCopy
import FlatV.EditAdvance
import FlatV.EditKey

/-! The removing branch of `edit` (`next.profile == 0`) up to the stores: the target must be
occupied, `keccak256(abi.encode(next))` must equal the blank key's hash, and the possession proof
must be empty. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {s : Sevm} {a b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

private theorem passed {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_118c_c20 (.done (.returned d))) :
    flag = 0 ∧ ∃ g, SFunc.RunCut prog s [] (St b S M g) t_11c3_c20 (.done (.returned d)) := by
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨h,_,p⟩
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  exact ⟨eqCheck_ne_zero h,_,p⟩

private theorem checked {flag blank empty x survivor len : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: blank :: empty :: x :: survivor :: len :: S) M G)
      t_1182_c19 (.done (.returned d))) :
    flag = 0 ∧ len = 0 ∧ ∃ g, SFunc.RunCut prog s []
      (St b (blank :: empty :: x :: survivor :: len :: S) M g) t_11c3_c20 (.done (.returned d)) := by
  ow at p
  obrto p with h
  swap
  · exact (h (passed p).1).elim
  walk 4 at p
  obtain ⟨ok,rest⟩ := passed p
  exact ⟨h,eqCheck_ne_zero (eqCheck_eq_zero ok),rest⟩

private theorem clearTop (x : Nat) (hx : x < 2^256) :
    115339776388732929035197660848497720713218148788040405586178452820382218977280 &&& x =
      2^248 * (x / 2^248) := by
  change ((2^8-1) * 2^248) &&& x = _
  rw [Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^248 < 2^8), Nat.mul_comm]

private theorem clearLow (x : Nat) (hx : x < 2^256) :
    115792089237316195423570985008687907852929702298719625575994209400481361428480 &&& x =
      2^128 * (x / 2^128) := by
  change ((2^128-1) * 2^128) &&& x = _
  rw [Nat.and_comm, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]

/-- `abi.encode(next)` of the calldata key (entry 134, through entry 197) at `32+f`. -/
theorem calldataEncoding (room : Room M f (224+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 (32+f) :: Nat.toB256 68 :: tag :: S) M G)
      t_475d_c134 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (224+f) :: S) m gas ∧ Room m f (224+n) ∧ Keeps M m f ∧
      (m.read (f+32) 192).1 = toU8 (editKeyBytes s) := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 197) (by decide) rfl p
  rw [Nat.add_comm 32 f] at a
  obtain ⟨_,_,rfl,r,k,_,last⟩ := encode_key (lenWord := 32) (pad := 0) (n := n) room a
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  rw [show f+32+192 = 224+f by omega]
  exact ⟨_,_,rfl,r,k,last⟩

/-- `calldataEncoding` at the free pointer itself. -/
theorem calldataAt (room : Room M f (192+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 f :: Nat.toB256 68 :: tag :: S) M G) t_475d_c134 (.returned d)) :
    ∃ m gas, d = St b (Nat.toB256 (f+192) :: S) m gas ∧ Room m f (192+n) ∧ Keeps M m f ∧
      (m.read f 192).1 = toU8 (editKeyBytes s) := by
  have p := run.cut
  ow at p
  obtain ⟨_,_,a,p⟩ := call (k := 197) (by decide) rfl p
  obtain ⟨_,_,rfl,r,k,_,last⟩ := encode_key (lenWord := 0) (pad := 0) (n := n)
    (by simpa only [Nat.zero_add] using room) (by simpa only [Nat.add_zero] using a)
  ow at p
  obtain ⟨_,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  simp only [Nat.add_zero, Nat.zero_add] at r last
  exact ⟨_,_,rfl,r,k,last⟩

def deletedLog (s : Sevm) : Log :=
  writtenLog s (Nat.toB256 (cdw s 36)) (Nat.toB256 0) (toU8 (editKeyBytes s))

private theorem logTail {w : Devm} {mem : Mem} {g fe : Nat}
    {blank empty x survivor posLen posPtr grantPos signer : B256}
    (ht : cdw s 36 < 2^128) (room : Room mem fe (192+n))
    (q : SFunc.RunCut prog s [] (St w (blank :: empty :: x :: survivor :: posLen :: posPtr :: grantPos ::
      Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) mem g) t_12ad_c21 (.done (.returned d))) :
    ∃ e m g', e.getStor = w.getStor ∧ (∀ z, e.getCode z = w.getCode z) ∧ e.logs = w.logs ++ [deletedLog s] ∧
      Room m fe (192+n) ∧ Keeps mem m fe ∧
      SFunc.RunCut prog s [] (St e (empty :: x :: survivor :: posLen :: posPtr :: grantPos ::
        Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) m g') t_13d5_c23 (.done (.returned d)) := by
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at q
  onorm at q
  obtain ⟨_,_,e,q⟩ := call (k := 134) (by decide) rfl q
  mnorm [fp] at e
  simp only [List.set] at e q
  obtain ⟨m1,_,rfl,r1,k1,enc⟩ := calldataAt (n := n) ⟨by mem_disch, by mem_simp; exact fp, lo, hi⟩ e
  clear e
  have wf1 := r1.wf
  have fp1 := r1.free
  ow at q
  mnorm [fp1] at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  have l192 : (2^256 + (fe+192) - fe) % 2^256 = 192 := by omega
  have htm : 340282366920938463463374607431768211455 &&& cdw s 36 = cdw s 36 := by
    rw [mask128, Nat.mod_eq_of_lt ht]
  simp only [Nat.reducePow] at l192
  simp only [l192, enc, htm] at q
  refine ⟨w.addLog (deletedLog s), _, _, rfl, fun _ => rfl, Devm.addLog_logs .., ⟨by mem_disch, ?_, lo, hi⟩, ?_, q⟩
  · mem_simp
    exact fp1
  · intro i l u
    have := k1 i l u
    unfold mword at this ⊢
    mem_simp
    exact this

/-- The removed row's dated history slot is cleared. -/
structure DateClear (s : Sevm) (v w : Devm) (target : Nat) : Prop where
  root : sto w s.currentTarget (mapSlot target 6) = 0
  other : ∀ j, j % 2^256 ≠ mapSlot target 6 % 2^256 → sto w s.currentTarget j = sto v s.currentTarget j

private theorem clearTail {V : Devm} {mem : Mem} {g fe : Nat}
    {blank empty x survivor posLen posPtr grantPos signer : B256}
    (fork : CoveredFork s.benvStat.fork) (ht : cdw s 36 < 2^128)
    (q : SFunc.RunCut prog s [] (St (afterSstore s V (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0))
      (Nat.toB256 4781 ::
        Nat.toB256 (115792089237316195423570985008687907853269984665640564039457584007913129639936 - cdw s 36) ::
        blank :: empty :: x :: survivor :: posLen ::
        posPtr :: grantPos :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) mem g)
      (t_1273_c20.branchTo 21) (.done (.returned d))) (room : Room mem fe (192+n)) :
    ∃ w e m g', DateClear s V w (cdw s 36) ∧ RootMark s w e (cdw s 36) ∧ e.logs = V.logs ++ [deletedLog s] ∧
      (∀ z, e.getCode z = V.getCode z) ∧ Room m fe (192+n) ∧ Keeps mem m fe ∧
      SFunc.RunCut prog s [] (St e (empty :: x :: survivor :: posLen :: posPtr :: grantPos ::
        Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: signer :: tag :: S) m g') t_13d5_c23 (.done (.returned d)) := by
  have hS := fork.shanghaiOnwards
  have date : DateClear s V (afterSstore s V (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0)) (cdw s 36) := by
    refine ⟨?_, ?_⟩
    · simp only [sto_afterSstore, ↓reduceIte, Nat.zero_mod]
    · intro j hj
      simp only [sto_afterSstore, hj, ↓reduceIte]
  obrto q with h
  · walk 9 at q
    try onorm at h
    have z : cdw s 36 = 0 := by
      simp only [Nat.reducePow] at ht h
      omega
    onorm at q
    have wlogs : (afterSstore s V (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0)).logs = V.logs :=
      afterSstore_logs ..
    have wcode : ∀ z, (afterSstore s V (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0)).getCode z =
      V.getCode z := fun z => afterSstore_getCode ..
    generalize afterSstore s V (Nat.toB256 (mapSlot (cdw s 36) 6)) (Nat.toB256 0) = w at q date wlogs wcode
    have pr := packRoot (sto_lt w s.currentTarget 0)
    simp only [Nat.reducePow] at pr
    simp only [pr] at q
    obtain ⟨e,m,g',st,code,logs,r,k,q⟩ := logTail ht room q
    have same := sto_of_stor (fun a => congrFun st a)
    refine ⟨w, e, m, g', date, ⟨?_, fun j hj => ?_⟩, ?_, ?_, r, k, q⟩
    · rw [ite_eq_left z, same]
      simp only [sto_afterSstore, ↓reduceIte, Nat.reducePow]
      have := sto_lt w s.currentTarget 0
      simp only [Nat.reducePow] at this
      omega
    · rw [same]
      simp only [Nat.reducePow] at hj
      simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, hj, ↓reduceIte]
    · rw [logs, afterSstore_logs, afterSload_logs, wlogs]
    · intro z
      rw [code, afterSstore_getCode, afterSload_getCode, wcode]
  · try onorm at h
    have z : cdw s 36 ≠ 0 := by
      intro z
      rw [z] at h
      exact h rfl
    obtain ⟨e,m,g',st,code,logs,r,k,q⟩ := logTail ht room q
    refine ⟨_, e, m, g', date, ⟨?_, fun j _ => ?_⟩, ?_, ?_, r, k, q⟩
    · rw [ite_eq_right z]
      exact sto_of_stor (fun a => congrFun st a) _ _
    · exact sto_of_stor (fun a => congrFun st a) _ _
    · rw [logs, afterSstore_logs]
    · intro z
      rw [code, afterSstore_getCode]

def deleteSpace := 640 + (192 + (advanceSpace + 224))

/-- The removing branch (`next.profile == 0`) from the branch at `t_10f1` to the manager check
(entry 23): the checks, `_advance`, the cleared row, the cleared history date, the root mark and
the `Written(target, 0, abi.encode(next))` event. -/
theorem deletePath {empty x : B256} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (deleteSpace + n)) (ht : cdw s 36 < 2^128) (zero : cdw s 68 = 0)
    (p : SFunc.RunCut prog s [] (St a (empty :: x :: Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
      Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) M G)
      t_10f1_c87 (.done (.returned d))) :
    empty = 0 ∧ sliceLen s 292 = 0 ∧ Hk (editKeyBytes s) = Hk (List.replicate 192 0) ∧ Fits s 68 ∧
    ∃ c v w e m g fe, Advanced s a (sto c s.currentTarget) ∧ newCount s a < 2^64 ∧
      RowWords s c v (cdw s 36) (fun _ => 0) 0 0 0 ∧ DateClear s v w (cdw s 36) ∧ RootMark s w e (cdw s 36) ∧
      e.logs = a.logs ++ [deletedLog s] ∧ (∀ z, e.getCode z = a.getCode z) ∧ Room m fe n ∧ f ≤ fe ∧
      SFunc.RunCut prog s [] (St e (empty :: x :: Nat.toB256 (cdw s 324) :: sliceLen s 292 :: slicePtr s 292 ::
        Nat.toB256 (grantPos s) :: Nat.toB256 68 :: Nat.toB256 (cdw s 36) :: Nat.toB256 (cdw s 4) :: tag :: S) m g)
        t_13d5_c23 (.done (.returned d)) := by
  unfold deleteSpace at room
  rw [show 640 + (192 + (advanceSpace + 224)) + n = 640 + (192 + (advanceSpace + (224 + n))) by omega] at room
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  ow at p
  rcases ric_branch p with ⟨_,_,p⟩ | ⟨nz,_,p⟩
  swap
  · onorm at nz
    exact (nz (by rw [zero])).elim
  ow at p
  mnorm [fp] at p
  simp only [List.set] at p
  obrto p with he
  swap
  · exact (he (checked p).1).elim
  ow at p
  mnorm [] at p
  simp only [List.set] at p
  obtain ⟨_,_,e,p⟩ := call (k := 170) (by decide) rfl p
  obtain ⟨m1,_,rfl,enc1,wf1,below1⟩ := eventKey (f := 32 + (f+192)) (ptr := f) (fields := fun _ => 0)
    (by mem_disch) lo (by omega) (by omega)
    ⟨by unfold mword; mem_simp, by unfold mword; mem_simp, by unfold mword; mem_simp,
      by unfold mword; mem_simp, by unfold mword; mem_simp, by unfold mword; mem_simp⟩
    ⟨by decide, by decide, by decide, by decide⟩ e
  clear e
  have fp1 : (m1.read 64 32).1.toB256 = Nat.toB256 (f+192) := by
    have := below1 64 (by omega)
    unfold mword at this
    rw [this]
    mem_simp
  ow at p
  mnorm [fp1] at p
  simp only [List.set] at p
  okec at p
  ow at p
  mnorm [] at p
  have size : (2^256 + (2^256 + (32 + (f + 384)) - (f + 192)) % 2^256 - 32) % 2^256 = 192 := by omega
  have size' : Nat.toB256 (2^256 + (2^256 + (32 + (f + 384)) - (f + 192)) % 2^256 - 32) = Nat.toB256 192 := by
    rw [← toB256_mod, size]
  simp only [Nat.reducePow] at size size'
  simp only [size, size', enc1, kec_toU8, List.set] at p
  obtain ⟨_,_,e,p⟩ := call (k := 134) (by decide) rfl p
  rw [show 32 + (32 + (f + 384)) = 32 + (f + 416) by omega] at e
  obtain ⟨m2,_,rfl,r2,k2,enc2⟩ := calldataEncoding (n := n)
    ⟨by mem_disch, by mem_simp; congr 1; omega, by omega, by omega⟩ e
  clear e
  have wf2 := r2.wf
  have fp2 := r2.free
  ow at p
  mnorm [fp2] at p
  simp only [List.set] at p
  okec at p
  ow at p
  mnorm [] at p
  have size2 : (2^256 + (2^256 + (224 + (f + 416)) - (f + 416)) % 2^256 - 32) % 2^256 = 192 := by omega
  simp only [Nat.reducePow] at size2
  rw [Nat.add_comm (f+416) 32] at enc2
  simp only [size2, enc2, kec_toU8] at p
  obrto p with h
  swap
  · exact (h (passed p).1).elim
  walk 4 at p
  obtain ⟨ok,g,p⟩ := passed p
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 132) (by decide) rfl p
  onorm at e
  obtain ⟨m3,_,rfl,fits,key⟩ := copy (ptr := f+640) (n := advanceSpace + (224 + n))
    (by mem_simp; congr 1; omega) e
  clear e
  obtain ⟨kat,r3,k3⟩ := key ⟨by mem_disch, by mem_simp; congr 1; omega, by omega, by omega⟩
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨u4,m4,_,hp,f4,rfl,adv,cnt,log4,code4,head4,r4,l4,u4',k4⟩ :=
    advance (n := 224 + n) fork r3 ht (by omega) le_rfl kat fits e
  clear e
  have htm : cdw s 36 &&& 340282366920938463463374607431768211455 = cdw s 36 := by
    rw [and128, Nat.mod_eq_of_lt ht]
  have hslot : kec (toU8 (be 32 (cdw s 36)) ++ toU8 (be 32 3)) = mapSlot (cdw s 36) 3 := by
    simp only [mapSlot, ← toU8_append, kec_toU8]
  have hdate : kec (toU8 (be 32 (cdw s 36)) ++ toU8 (be 32 6)) = mapSlot (cdw s 36) 6 := by
    simp only [mapSlot, ← toU8_append, kec_toU8]
  have wf4 := r4.wf
  ow at p
  onorm at p
  try simp only [htm] at p
  okec at p
  mnorm [hslot] at p
  have hK : mapSlot (cdw s 36) 3 < 2^256 := Hk_lt _
  generalize hKdef : mapSlot (cdw s 36) 3 = K at p hK
  ow at p
  onorm at p
  okec at p
  mnorm [hdate] at p
  have o2 := sto_lt u4 s.currentTarget (K+2)
  have o3 := sto_lt u4 s.currentTarget (K+3)
  have d20 : (K + 2) % 2^256 ≠ K % 2^256 := by omega
  have d21 : (K + 2) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d30 : (K + 3) % 2^256 ≠ K % 2^256 := by omega
  have d31 : (K + 3) % 2^256 ≠ (K + 1) % 2^256 := by omega
  have d32 : (K + 3) % 2^256 ≠ (K + 2) % 2^256 := by omega
  simp only [Nat.reducePow] at d20 d21 d30 d31 d32
  simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, d20, d21, d30, d31, d32, ↓reduceIte] at p
  have c2 := clearTop _ o2
  have c3 := clearLow _ o3
  simp only [Nat.reducePow] at c2 c3
  simp only [c2, c3] at p
  ow at p
  onorm at p
  have wf4 := r4.wf
  obtain ⟨w,e5,m5,g5,date,root,logs5,code5,r5,_,q⟩ := clearTail (n := 32 + n) fork ht p
    ⟨by mem_disch, by mem_simp; exact r4.free, r4.low, by have := r4.high; omega⟩
  have hcode : (0 : Nat) = Flat.Storage.builtinCode ((fun _ => 0) 0) := by decide
  have rows := rowWordsFive (s := s) (b := u4) (target := cdw s 36) (fields := fun _ => 0) (stamp := 0) (e := 0)
    (epoch := 0) (code := 0) (pv := 0)
    (W2 := 452312848583266388373324160190187140051835877600158453279131187530910662656 *
      (sto u4 s.currentTarget (K + 2) / 452312848583266388373324160190187140051835877600158453279131187530910662656))
    (W3 := 340282366920938463463374607431768211456 *
      (sto u4 s.currentTarget (K + 3) / 340282366920938463463374607431768211456))
    hKdef hK (fun _ => by decide) ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide)
    hcode (by simp) (by simp) (by simp)
  have blank0 : fieldBytes (fun _ => 0) = List.replicate 192 0 := by decide
  have hash : Hk (editKeyBytes s) = Hk (List.replicate 192 0) := by
    rw [← blank0]
    by_contra hne
    rw [ite_eq_left hne] at h
    exact absurd h (by decide)
  refine ⟨he, eqCheck_ne_zero (eqCheck_eq_zero ok), hash, fits,
    u4, _, w, e5, m5, g5, f4, adv, cnt, rows, date, root, ?_, ?_, ⟨r5.wf, r5.free, r5.low, by have := r5.high; omega⟩,
    by omega, q⟩
  · rw [logs5]
    simp only [afterSstore_logs, afterSload_logs, log4]
  · intro z
    rw [code5]
    simp only [afterSstore_getCode, afterSload_getCode, code4]

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.deletePath
