import FlatV.EditAdvance
import FlatV.EditEnc
import FlatV.EditFact
import FlatV.EditKey
import FlatV.EditDate
import FlatV.EditEvents

/-! `_install(target, k, oldRoot, prior, authority, acceptance)` (entry 136): the group
update, the context over the advanced head, the registration stamp, the five row words
(with `_rootWritten` for row 0), the dated history root and the two events. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000
variable {s : Sevm} {b d : Devm} {M : Mem} {f n G : Nat} {tag : B256} {S : List B256}

/-- `dated[target] = Registration.date(oldRoot, stamp, block.timestamp)`. -/
structure DateWrite (s : Sevm) (w u : Devm) (target stamp oldRoot : Nat) : Prop where
  root : sto u s.currentTarget (mapSlot target 6) = dateHash oldRoot stamp s.benvStat.time.toNat
  nonzero : dateHash oldRoot stamp s.benvStat.time.toNat ≠ 0
  other : ∀ j, j % 2^256 ≠ mapSlot target 6 % 2^256 → sto u s.currentTarget j = sto w s.currentTarget j

def installSpace := advanceSpace + 1600

/-- `keccak256(abi.encode(_domain(), target, h))` for the advanced head, with the plan
read after `_advance` (state `c`). -/
def installContext (s : Sevm) (c : Devm) (target : Nat) (fields : Nat → Nat) (h : HeadWords) : Nat :=
  contextHash (domainWord s (planWord s c % 2^256)) target (installHash target fields h) h.epoch (h.writes + 1)

def installStamp (s : Sevm) (c : Devm) (target : Nat) (fields : Nat → Nat) (h : HeadWords)
    (prior authority acceptance : Nat) : Nat :=
  bindHash prior (installContext s c target fields h) authority acceptance

def installLogs (s : Sevm) (c : Devm) (target : Nat) (fields : Nat → Nat) (h : HeadWords)
    (prior authority acceptance : Nat) : List Log :=
  [installedLog s (Nat.toB256 (installStamp s c target fields h prior authority acceptance)) (Nat.toB256 prior)
    (Nat.toB256 (installContext s c target fields h)) (Nat.toB256 authority) (Nat.toB256 acceptance),
   writtenLog s (Nat.toB256 target) (Nat.toB256 (installStamp s c target fields h prior authority acceptance))
    (toU8 (fieldBytes fields))]

/-- Everything `_install` does, from the state `b` before `_advance`: `c` after the two head
stores, `v` after the five row words, `w` after `_rootWritten`, `u` after the dated root. -/
def Installed (s : Sevm) (b u : Devm) (target : Nat) (fields : Nat → Nat)
    (oldRoot prior authority acceptance : Nat) : Prop :=
  let h := headOf s b target
  ∃ c v w, HeadUpdate target fields h (sto b s.currentTarget) (sto c s.currentTarget) ∧ h.writes + 1 < 2^64 ∧
    installStamp s c target fields h prior authority acceptance ≠ 0 ∧
    RowWords s c v target fields (installStamp s c target fields h prior authority acceptance)
      (eraWord (sto c s.currentTarget)) h.epoch ∧
    RootMark s v w target ∧ DateWrite s w u target (installStamp s c target fields h prior authority acceptance) oldRoot ∧
    u.logs = b.logs ++ installLogs s c target fields h prior authority acceptance ∧
    (∀ x, u.getCode x = b.getCode x) ∧ (∀ x, c.getCode x = b.getCode x)

theorem roomLess {m : Mem} {a k k' : Nat} (r : Room m a k) (le : k' ≤ k) : Room m a k' :=
  ⟨r.wf, r.free, r.low, by have := r.high; omega⟩

theorem installRun {target ptr oldRoot prior authority acceptance : Nat} {fields : Nat → Nat}
    (fork : CoveredFork s.benvStat.fork) (room : Room M f (installSpace+n))
    (ht : target < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields) (bounds : ∀ j, fields j < 2^256)
    (run : SFunc.Run prog s (St b (Nat.toB256 acceptance :: Nat.toB256 authority :: Nat.toB256 prior ::
      Nat.toB256 oldRoot :: Nat.toB256 ptr :: Nat.toB256 target :: tag :: S) M G) t_284b_c136 (.returned d)) :
    ∃ u m g fe, d = St u S m g ∧ Installed s b u target fields oldRoot prior authority acceptance ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + installSpace ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold installSpace at hi
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 133) (by decide) rfl p
  obtain ⟨c,m1,_,hp,f1,rfl,upd,inc,log1,code1,hin,r1,l1,u1,k1⟩ :=
    advanceFields (n := 1600+n) fork ⟨wf,fp,lo,by omega⟩ ht lower outside key fits e
  clear e
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 199) (by decide) rfl p
  have log2 := silentCall (k := 199) (by decide) rfl e
  obtain ⟨c2,m2,_,f2,sc2,rfl,r2,l2,u2,k2⟩ := domainRun (n := 1152+n) fork (roomLess r1 (by omega)) e
  clear e
  have wf2 := r2.wf
  have fp2 := r2.free
  have lo2 := r2.low
  have hi2 := r2.high
  have hb := headOf_bounds s b target
  have h0 : mword m2 hp = Nat.toB256 (installHash target fields (headOf s b target)) :=
    (k2 hp (by have := hin.lo; omega) (by have := hin.hi; omega)).trans hin.digest
  have h1 : mword m2 (hp+32) = Nat.toB256 (headOf s b target).epoch :=
    (k2 _ (by have := hin.lo; omega) (by have := hin.hi; omega)).trans hin.epoch
  have h2 : mword m2 (hp+64) = Nat.toB256 ((headOf s b target).writes + 1) :=
    (k2 _ (by have := hin.lo; omega) (by have := hin.hi; omega)).trans hin.writes
  ow at p
  mnorm [fp2] at p
  obtain ⟨_,_,e,p⟩ := call (k := 200) (by decide) rfl p
  obtain ⟨m3,_,rfl,r3,k3,ctx⟩ := linkEncoding (M := (m2.read 64 32).2) (n := 960+n) (f := f2)
    ⟨by mem_disch, by mem_simp; exact fp2, lo2, by omega⟩ ht (by have := hin.hi; omega)
    ⟨by unfold mword at h0 ⊢; mem_simp; exact h0, by unfold mword at h1 ⊢; mem_simp; exact h1,
     by unfold mword at h2 ⊢; mem_simp; exact h2⟩ hb.2.1 inc e
  clear e
  have wf3 := r3.wf
  have fp3 := r3.free
  ow at p
  mnorm [fp3] at p
  enclen f2 192 at p
  okec at p
  onorm at p
  simp (disch := mem_disch) only [read_extend, read_write_disj, Nat.add_comm 32 f2, ctx] at p
  ow at p
  mnorm [] at p
  obtain ⟨_,_,e,p⟩ := call (k := 201) (by decide) rfl p
  simp only [List.set] at e p
  obtain ⟨nz,m4,_,rfl,r4,k4⟩ := stamp (f := 288+f2) (n := 576+n) (j := 192+f2)
    ⟨by mem_disch, by mem_simp; congr 1; omega, by omega, by omega⟩ (by omega)
    (by unfold mword; mem_simp; rfl) (by unfold mword; mem_simp; rfl) (by unfold mword; mem_simp; rfl) e
  clear e
  generalize hCT : contextHash (domainWord s (planWord s c % 115792089237316195423570985008687907853269984665640564039457584007913129639936)) target
    (installHash target fields (headOf s b target)) (headOf s b target).epoch
    ((headOf s b target).writes + 1) = CT at p nz
  generalize hST : bindHash prior CT authority acceptance = ST at p nz
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 112) (by decide) rfl p
  have log5 := silentCall (k := 112) (by decide) rfl e
  obtain ⟨c5,_,sc5,rfl⟩ := eraRun fork e
  clear e
  have ew := eraWord_pos (sto c2 s.currentTarget)
  have hlo := hin.lo
  have hhi := hin.hi
  have kk2 : Keeps M m2 f := k1.thenKeep k2 l1
  have kk3 : Keeps M m3 f := by
    refine kk2.thenKeep (Keeps.thenKeep ?_ k3 le_rfl) (by omega)
    intro i a h
    unfold mword
    mem_simp
  have kk4 : Keeps M m4 f := by
    refine kk3.thenKeep (Keeps.thenKeep (f := f2) ?_ k4 (by omega)) (by omega)
    intro i a h
    unfold mword
    mem_simp
  have e3 : mword m3 (hp+32) = Nat.toB256 (headOf s b target).epoch := by
    rw [k3 _ (by omega) (by omega)]
    unfold mword at h1 ⊢
    mem_simp
    exact h1
  have e4 : (m4.read (32+hp) 32).1.toB256 = Nat.toB256 (headOf s b target).epoch := by
    rw [Nat.add_comm]
    have := k4 (hp+32) (by omega) (by omega)
    unfold mword at this e3
    rw [this]
    mem_simp
    exact e3
  have wf4 := r4.wf
  have fp4 := r4.free
  ow at p
  mnorm [e4, fp4] at p
  obtain ⟨_,_,e,p⟩ := call (k := 202) (by decide) rfl p
  have hSTl : ST < 2^256 := hST ▸ Hk_lt _
  obtain ⟨u6,v6,m6,_,rfl,rows,root,log6,code6,r6,k6⟩ := storeRun (M := m4.extend (32+hp) 32) (f := 480+f2)
    (n := 256+n) (stamp := ST) fork ⟨by mem_disch, by mem_simp; rw [fp4]; congr 1; omega, by omega, by omega⟩ ht
    lower (by omega) ((key.transport kk4 lower outside).transport (fun i a h => by unfold mword; mem_simp) lower
    (by omega)) fits hSTl ew.2 hb.2.1 e bounds
  clear e
  ow at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_timestamp step
  clear step
  ow at p
  obtain ⟨_,_,e,p⟩ := call (k := 175) (by decide) rfl p
  simp only [List.set] at e p
  obtain ⟨dnz,m7,_,rfl,r7,k7⟩ := datedHash (n := 96+n) (roomLess r6 (by omega)) e
  clear e
  have wf7 := r7.wf
  have fp7 := r7.free
  have htm : target &&& 340282366920938463463374607431768211455 = target := by
    rw [and128, Nat.mod_eq_of_lt ht]
  ow at p
  onorm at p
  simp only [htm] at p
  okec at p
  have hslot : kec (toU8 (be 32 target) ++ toU8 (be 32 6)) = mapSlot target 6 := by
    simp only [mapSlot, ← toU8_append, kec_toU8]
  mnorm [hslot, fp7] at p
  ow at p
  mnorm [fp7] at p
  obtain ⟨_,step,p⟩ := ric_next p
  obtain ⟨_,rfl⟩ := ri_timestamp step
  clear step
  ow at p
  mnorm [fp7] at p
  have kk7 : Keeps M m7 f := by
    refine kk4.thenKeep (Keeps.thenKeep (f := 480+f2) ?_ (k6.thenKeep k7 (by omega)) le_rfl) (by omega)
    intro i a h
    unfold mword
    mem_simp
  obtain ⟨_,_,e,p⟩ := call (k := 170) (by decide) rfl p
  simp only [List.set] at e p
  obtain ⟨m8,_,rfl,payload,wf8,below8⟩ := eventKey (by mem_disch) lower (by omega) (by omega)
    (key.transport (kk7.thenKeep (fun i a h => by unfold mword; mem_simp) le_rfl) lower outside) fits e
  clear e
  have f8 : (m8.read 64 32).1.toB256 = Nat.toB256 (480 + (f2 + 480)) := by
    have := below8 64 (by omega)
    unfold mword at this
    rw [this]
    mem_simp
    rw [fp7]
    congr 1
  have l192 : (Nat.toB256 (480 + (f2 + 480) + 192) - Nat.toB256 (480 + (f2 + 480))).toNat = 192 := by
    rw [sub_eq, toNat_toB256']
    omega
  have clean : (Nat.toB256 (480 + (f2 + 480))).toNat = 480 + (f2 + 480) := by
    rw [toNat_toB256']
    omega
  have l128 : (115792089237316195423570985008687907853269984665640564039457584007913129639936 + (128 + (480 + (f2 + 480))) - (480 + (f2 + 480))) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = 128 := by omega
  ow at p
  simp only [show (Bytes.toB256 [64]).toNat = 64 by decide, f8, l192, clean, l128] at p
  obtain ⟨g9,eq⟩ := ric_ret p
  cases eq
  have st2 : sto c2 = sto c := sto_state sc2
  have st5 : sto c5 = sto c := sto_state (sc5.trans sc2)
  have hCTeq : installContext s c target fields (headOf s b target) = CT := by
    rw [← hCT]
    rfl
  have hSTeq : installStamp s c target fields (headOf s b target) prior authority acceptance = ST := by
    rw [← hST]
    unfold installStamp
    rw [hCTeq]
  have htm' : 340282366920938463463374607431768211455 &&& target = target := by
    rw [Nat.land_comm]
    exact htm
  have wfa : Mem.Wf ((((m7.write 0 (Nat.toB256 target).toBytes).write 32 (Nat.toB256 6).toBytes).extend 0 64).extend
      64 32) := by mem_disch
  have open4 := opening (f := 480 + (f2 + 480)) (context := Nat.toB256 CT) (authority := Nat.toB256 authority)
    (acceptance := Nat.toB256 acceptance) (time := s.benvStat.time) wfa
  rw [show 480 + (f2 + 480) + 32 = 480 + (f2 + 512) by omega, show 480 + (f2 + 480) + 64 = 480 + (f2 + 544) by omega,
    show 480 + (f2 + 480) + 96 = 480 + (f2 + 576) by omega] at open4
  refine ⟨_, _, _, 480 + (f2 + 480), rfl, ?_, ⟨by mem_disch, ?_, by omega, by omega⟩, by omega,
    by unfold installSpace; omega, ?_⟩
  · refine ⟨c, v6, u6, upd, inc, ?_, ?_, root, ?_, ?_, ?_, ?_⟩
    · rw [hSTeq]
      exact nz
    · rw [hSTeq, ← st2]
      exact ⟨rows.row, fun j hj => (rows.other j hj).trans (by rw [st5])⟩
    · rw [hSTeq]
      refine ⟨?_, dnz, ?_⟩
      · simp only [sto_addLog, sto_afterSstore, ↓reduceIte]
        exact Nat.mod_eq_of_lt (Hk_lt _)
      · intro j hj
        simp only [sto_addLog, sto_afterSstore, hj, ↓reduceIte]
    · simp only [installLogs, hSTeq, hCTeq]
      have log5' : c5.logs = c2.logs := log5
      have log2' : c2.logs = c.logs := log2
      rw [Devm.addLog_logs, Devm.addLog_logs, afterSstore_logs, log6, log5', log2', log1, List.append_assoc,
        open4, htm', read_snd, read_extend, payload]
      unfold installedLog writtenLog
      rfl
    · intro x
      show (afterSstore s u6 _ _).getCode x = _
      rw [afterSstore_getCode, code6]
      unfold Devm.getCode Devm.getAcct
      rw [sc5, sc2]
      exact code1 x
    · exact code1
  · mem_simp
    exact f8
  · intro i a h
    have e8 := below8 i (by omega)
    rw [← kk7 i a h]
    unfold mword at e8 ⊢
    simp (disch := mem_disch) only [read_snd, read_extend]
    rw [e8]
    mem_simp

end Blanc.Lift.FlatSafeOwner.Edit

#print axioms Blanc.Lift.FlatSafeOwner.Edit.installRun
