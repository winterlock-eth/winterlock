import FlatV.EditHeadEncoding
import FlatV.EditPack
import FlatV.RetireStores

/-! `_advance(target, k)` (entry 133): `era()`, `_head(e, target >> 64)`, the write
digest, the checked increment and the two stores; it returns the advanced head. -/
namespace Blanc.Lift.FlatSafeOwner.Edit
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4500000
variable {s : Sevm} {b d : Devm} {M : Mem} {f G n : Nat} {tag : B256} {S : List B256}

/-- The checked `uint64` increment of the write count (entry 196): panics on overflow. -/
theorem incRun {x : Nat}
    (run : SFunc.Run prog s (St b (Nat.toB256 x :: tag :: S) M G) t_4a5c_c196 (.returned d)) :
    ∃ g, d = St b (Nat.toB256 (x % 2^64 + 1) :: S) M g ∧ x % 2^64 + 1 < 2^64 := by
  have p := run.cut
  ow at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,p⟩
  · ow at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  ow at p
  obtain ⟨g,eq⟩ := ric_ret p
  onorm at h eq
  cases eq
  have hx := Nat.mod_lt x (show 0 < 2^64 by decide)
  have e1 : x % 2^256 % 2^64 = x % 2^64 := Nat.mod_mod_of_dvd x (by decide)
  simp only [Nat.reducePow] at hx e1 h
  rw [e1] at h
  refine ⟨g, St.congrStack ?_, ?_⟩
  · simp only [List.set, e1, Nat.reducePow, Nat.add_comm 1]
  · simp only [Nat.reducePow]
    omega

/-- The packed second head word after `_advance`: epoch, writes and the kept upper half. -/
theorem packAdvance {x e w : Nat} (hx : x < 2^256) (he : e < 2^64) (hw : w < 2^64) :
    (Nat.toB256 18446744073709551615 &&& Nat.toB256 e ||| Nat.toB256 (x &&&
      115792089237316195423570985008687907852929702298719625575994209400481361428480)) |||
      Nat.toB256 (18446744073709551616 * w) = Nat.toB256 (2^128 * (x / 2^128) + (2^64 * w + e)) := by
  have hi : x &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480 =
      2^128 * (x / 2^128) := by
    rw [show 115792089237316195423570985008687907852929702298719625575994209400481361428480 =
      (2^128-1)*2^128 by decide, and_mask, Nat.mod_eq_of_lt (by omega : x / 2^128 < 2^128), Nat.mul_comm]
  have lo : Nat.toB256 18446744073709551615 &&& Nat.toB256 e = Nat.toB256 e := by
    have he' : e % 18446744073709551616 = e := Nat.mod_eq_of_lt he
    rw [and_eq, Nat.mod_eq_of_lt (by omega : e < 2^256)]
    simp only [Nat.reducePow, Nat.reduceMod, mask64, he']
  have mid : 2^64 * w + e < 2^128 := by omega
  rw [lo, hi]
  apply B256.toNat_inj
  rw [B256.toNat_or, B256.toNat_or, toNat_toB256', toNat_toB256', toNat_toB256', toNat_toB256',
    Nat.mod_eq_of_lt (by omega : e < 2^256), Nat.mod_eq_of_lt (by omega : 2^128 * (x / 2^128) < 2^256),
    Nat.mod_eq_of_lt (by omega : 18446744073709551616 * w < 2^256), Nat.mod_eq_of_lt (by omega),
    Nat.two_pow_add_eq_or_of_lt mid, Nat.two_pow_add_eq_or_of_lt he]
  rw [show (18446744073709551616 : Nat) = 2^64 from rfl, Nat.or_comm e, Nat.or_assoc, Nat.or_comm e]

/-- The head struct, `_head`'s budget and the encoding. -/
def advanceSpace := 96 + 4288 + 384

theorem advanceFields {dest ptr : Nat} {fields : Nat → Nat} (fork : CoveredFork s.benvStat.fork)
    (room : Room M f (advanceSpace+n))
    (ht : dest < 2^128) (lower : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : MemoryKey M ptr fields) (fits : Widths fields)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 dest :: tag :: S) M G) t_24f3_c133 (.returned d)) :
    let h := headOf s b dest
    ∃ u m g hp fe, d = St u (Nat.toB256 hp :: S) m g ∧
      HeadUpdate dest fields h (sto b s.currentTarget) (sto u s.currentTarget) ∧ h.writes + 1 < 2^64 ∧
      u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧
      HeadIn m f fe hp ⟨installHash dest fields h, h.epoch, h.writes + 1⟩ ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + advanceSpace ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  obtain ⟨wf,fp,lo,hi⟩ := room
  unfold advanceSpace at hi
  have p := run.cut
  ow at p
  mnorm [fp] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 112) (by decide) rfl p
  have log1 := silentCall (k := 112) (by decide) rfl e
  obtain ⟨a1,_,sa1,rfl⟩ := eraRun fork e
  clear e
  have ew := eraWord_pos (sto b s.currentTarget)
  ow at p
  onorm at p
  simp only [List.set] at p
  have hgrp : dest / 18446744073709551616 = dest / 2^64 % 2^64 := by omega
  have hg : dest / 2^64 % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
  rw [hgrp] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 172) (by decide) rfl p
  have log2 := silentCall (k := 172) (by decide) rfl e
  obtain ⟨a2,m2,_,hp,f2,sa2,rfl,hin,r2,l2,u2,k2⟩ :=
    headRun (f := f+96) (n := 384+n) fork ⟨by mem_disch, by mem_simp, by omega, by omega⟩ ew.2 hg e
  clear e
  have st1 : sto a1 = sto b := sto_state sa1
  rw [st1, genesisMaterial_state sa1] at hin
  have hb := headWords_bounds (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
    (dest / 2^64 % 2^64) (sto_lt _ _ _)
  have hd := hin.digest
  have he := hin.epoch
  have hw := hin.writes
  have hh := hin.hi
  have hl := hin.lo
  have wf2 := r2.wf
  have fp2 := r2.free
  have lo2 := r2.low
  have hi2 := r2.high
  unfold mword at hd he hw
  ow at p
  mnorm [hd, he, hw, fp2, Nat.add_comm 32 hp, Nat.add_comm 64 hp] at p
  simp only [List.set] at p
  have k12 : Keeps M m2 f := by
    refine Keeps.thenKeep ?_ k2 (by omega)
    intro i l u
    unfold mword
    mem_simp
  have hgrp' : dest / 2^64 % 2^64 = dest / 18446744073709551616 := by omega
  rw [hgrp'] at hb
  obtain ⟨_,_,e,p⟩ := enter (k := 195) (by decide) rfl p
  have log3 := silentCall (k := 195) (by decide) rfl e
  have kx : Keeps M ((((m2.extend hp 32).extend (hp + 32) 32).extend (hp + 64) 32).extend 64 32) f := by
    refine k12.thenKeep ?_ le_rfl
    intro i l u
    unfold mword
    simp only [read_extend]
  obtain ⟨m3,_,rfl,r3,k3,digest⟩ := headEncoding
    (M := (((m2.extend hp 32).extend (hp + 32) 32).extend (hp + 64) 32).extend 64 32) (f := f2) (n := n) ht
    (by omega) (key.transport kx lower outside) fits hb.2.1 hb.2.2
    ⟨by mem_disch, by simp only [read_extend]; exact fp2, lo2, by omega⟩ e
  clear e
  have wf3 := r3.wf
  have fp3 := r3.free
  have w64 : mword m3 (hp+64) =
      Nat.toB256 (headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
        (dest / 18446744073709551616)).writes := by
    rw [k3 _ (by omega) (by omega)]
    unfold mword
    simp only [read_extend]
    rw [hgrp'] at hw
    exact hw
  unfold mword at w64
  rw [show 32 + f2 + 352 = f2 + 384 by omega] at p
  ow at p
  mnorm [fp3] at p
  enclen f2 384 at p
  okec at p
  onorm at p
  simp (disch := mem_disch) only [read_extend, read_write_disj, digest] at p
  ow at p
  mnorm [w64] at p
  obtain ⟨_,_,e,p⟩ := call (k := 196) (by decide) rfl p
  obtain ⟨_,rfl,inc⟩ := incRun e
  clear e
  ow at p
  simp only [List.set] at p
  mnorm [mask64] at p
  okec at p
  ow at p
  okec at p
  ow at p
  mnorm [mask64] at p
  have hk : kec (toU8 (be 32 (dest / 18446744073709551616)) ++
      toU8 (be 32 (kec (toU8 (be 32 (eraWord (sto b s.currentTarget))) ++ toU8 (be 32 2))))) =
      headSlot (eraWord (sto b s.currentTarget)) (dest / 18446744073709551616) := by
    simp only [headSlot, mapSlot, ← toU8_append, kec_toU8]
  have w32 : (m3.read (hp + 32) 32).1.toB256 =
      Nat.toB256 (headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
        (dest / 18446744073709551616)).epoch := by
    have := k3 (hp+32) (by omega) (by omega)
    unfold mword at this
    rw [this]
    simp only [read_extend]
    rw [hgrp'] at he
    exact he
  simp only [hk, w32, List.set] at p
  obtain ⟨gas,eq⟩ := ric_ret p
  cases eq
  have st2 : sto a2 = sto b := (sto_state sa2).trans st1
  simp only [headOf]
  rw [hgrp']
  generalize hW : headWords (sto b s.currentTarget) (genesisMaterial s b) (eraWord (sto b s.currentTarget))
    (dest / 18446744073709551616) = W at *
  have hK : headSlot (eraWord (sto b s.currentTarget)) (dest / 18446744073709551616) < 2^256 := Hk_lt _
  have hI : installHead dest (sto b s.currentTarget) =
      headSlot (eraWord (sto b s.currentTarget)) (dest / 18446744073709551616) := by
    unfold installHead
    rw [hgrp']
  generalize headSlot (eraWord (sto b s.currentTarget)) (dest / 18446744073709551616) = K at *
  have diff : (K + 1) % 2^256 ≠ K % 2^256 := by omega
  have x1 := sto_lt b s.currentTarget (K + 1)
  have wW : W.writes < 2^64 := hb.2.2
  have eW : W.epoch < 2^64 := hb.2.1
  have hD : installHash dest fields W < 2^256 := Hk_lt _
  simp only [Nat.reducePow] at diff x1 wW eW hD inc hK
  have wm : W.writes % 18446744073709551616 = W.writes := Nat.mod_eq_of_lt wW
  rw [wm] at inc
  simp only [sto_afterSstore, Nat.reducePow, ite_eq_right diff, st2]
  rw [packAdvance x1 eW inc]
  refine ⟨_,_,_,hp,f2+384,rfl,⟨?_,?_,?_,?_,?_⟩,inc,?_,?_,⟨by omega,by omega,?_,?_,?_⟩,
    ⟨by mem_disch,?_,by omega,by omega⟩,by omega,by unfold advanceSpace; omega,?_⟩
  · simp only [hI, sto_afterSstore, sto_afterSload, Nat.reducePow, ite_eq_right (Ne.symm diff), ↓reduceIte,
      Nat.mod_eq_of_lt hD]
  · simp only [hI, sto_afterSstore, Nat.reducePow, ↓reduceIte]
    omega
  · simp only [hI, sto_afterSstore, Nat.reducePow, ↓reduceIte]
    omega
  · simp only [hI, sto_afterSstore, Nat.reducePow, ↓reduceIte]
    omega
  · intro j h1 h2
    rw [hI] at h1 h2
    simp only [Nat.reducePow] at h1 h2
    simp only [sto_afterSstore, sto_afterSload, Nat.reducePow, ite_eq_right h1, ite_eq_right h2, st2]
  · simp only [afterSstore_logs, afterSload_logs]
    exact log2.trans log1
  · intro x
    simp only [afterSstore_getCode, afterSload_getCode]
    unfold Devm.getCode Devm.getAcct
    rw [sa2.trans sa1]
  · unfold mword
    mem_simp
  · unfold mword
    mem_simp
    exact w32
  · unfold mword
    mem_simp
  · mem_simp
  · have k3' : Keeps ((((m2.extend hp 32).extend (hp + 32) 32).extend (hp + 64) 32).extend 64 32) m3 f :=
      fun i l u => k3 i l (by omega)
    refine kx.thenKeep (k3'.thenKeep ?_ le_rfl) le_rfl
    intro i l u
    unfold mword
    mem_simp

/-- The edit's group update: the calldata key copied to memory at `ptr`. -/
theorem advance {ptr : Nat} (fork : CoveredFork s.benvStat.fork) (room : Room M f (advanceSpace+n))
    (ht : cdw s 36 < 2^128) (lo : 128 ≤ ptr) (outside : ptr+192 ≤ f)
    (key : KeyAt s M ptr 68) (fits : Fits s 68)
    (run : SFunc.Run prog s (St b (Nat.toB256 ptr :: Nat.toB256 (cdw s 36) :: tag :: S) M G)
      t_24f3_c133 (.returned d)) :
    ∃ u m g hp fe, d = St u (Nat.toB256 hp :: S) m g ∧
      Advanced s b (sto u s.currentTarget) ∧ newCount s b < 2^64 ∧
      u.logs = b.logs ∧ (∀ x, u.getCode x = b.getCode x) ∧
      HeadIn m f fe hp ⟨writeHash s b, oldEpoch s b, newCount s b⟩ ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + advanceSpace ∧ Keeps M m f :=
  advanceFields fork room ht lo outside key.generic fits.generic run

end Blanc.Lift.FlatSafeOwner.Edit
#print axioms Blanc.Lift.FlatSafeOwner.Edit.advanceFields
