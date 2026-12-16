import FlatV.GenesisHash

/-! `FlatOwner._genesis(material)`: era 1's plan hash, group 0's head after the
bootstrap write, its registration context and row 0's stamp. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G : Nat} {tag : B256} {S : List B256}

/-- `_genesis(material)` returns (plan hash, head, context, stamp); the head is
the three words at the returned pointer. -/
theorem genesisRun {pk f n : Nat} (hpk : pk < 2^256) (room : Room M f (4096+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 pk :: tag :: S) M G) t_1fe5_c143 (.returned d)) :
    ∃ m g, Room m (f+2144) (1952+n) ∧ Keeps M m f ∧
      mword m (f+512) = Nat.toB256 (genesisHeadOf pk) ∧ mword m (f+544) = Nat.toB256 0 ∧
      mword m (f+576) = Nat.toB256 1 ∧
      d = St b (Nat.toB256 (genesisStampOf s pk) :: Nat.toB256 (genesisContextOf s pk) ::
        Nat.toB256 (f+512) :: Nat.toB256 (genesisPlanOf pk) :: S) m g := by
  obtain ⟨m,g,r,k,h0,h1,h2,h3,p⟩ := genesisFirst room run
  rw [Nat.mod_eq_of_lt hpk] at p
  have wf := r.wf
  have fp := r.free
  unfold mword at h0 h1 h2 h3
  obtain ⟨_,_,e,p⟩ := enter (k := 203) (by decide) rfl p
  obtain ⟨m2,g2,r2,k2,hd⟩ := domainOfRun (f := f+1376) (n := 2560+n) ⟨r.wf,r.free,r.low,by have := r.high; omega⟩ e
  have b0 := k2 (f+512) (by omega) (by omega)
  have b1 := k2 (f+544) (by omega) (by omega)
  have b2 := k2 (f+576) (by omega) (by omega)
  have b3 := k2 (f+160) (by omega) (by omega)
  unfold mword at b0 b1 b2 b3
  rw [h0] at b0
  rw [h1] at b1
  rw [h2] at b2
  rw [h3] at b3
  have fp2 := r2.free
  have wf2 := r2.wf
  simp only [Nat.add_assoc, Nat.reduceAdd] at fp2 r2
  subst hd
  clear e
  ow at p
  mnorm [fp2, b0, b1, b2, b3, List.set, genesisPlanOf_mod] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 200) (by decide) rfl p
  have q := e.cut
  ow at q
  obtain ⟨_,q⟩ := ric_jump (by decide) rfl q
  ow at q
  obtain ⟨_,eq⟩ := ric_ret q
  cases eq
  clear e
  ow at p
  okec at p
  ow at p
  have hi2 := r2.high
  simp only [Nat.reducePow] at hi2
  mnorm [fp2, b0, b1, b2, b3, List.set, Nat.add_comm 32 (f+1536), Nat.add_comm 64 (f+96)] at p
  enclen (f+1536) 192 at p
  simp (disch := mem_disch) only [read160, read_extend, read_write_word, read_write_disj,
    Nat.add_assoc, Nat.reduceAdd, ← toU8_append, kec_toU8, ← List.append_assoc] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 135) (by decide) rfl p
  obtain ⟨m3,g3,r3,k3,hd⟩ := factRun (f := f+1824) (n := 2144+n)
    ⟨by mem_disch, by mem_simp; rw [Nat.add_comm], by omega, by omega⟩ e
  have c0 := k3 (f+1728) (by omega) (by omega)
  unfold mword at c0
  mem_simp at c0
  have fp3 := r3.free
  have wf3 := r3.wf
  have hi3 := r3.high
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reducePow] at fp3 r3 hi3
  subst hd
  clear e
  ow at p
  mnorm [fp3, c0, List.set, Nat.add_comm 32 (f+1728), Nat.add_comm 32 (f+1760)] at p
  obtain ⟨_,_,e,p⟩ := enter (k := 201) (by decide) rfl p
  have lsf : Flat.Storage.lsfId % 2^256 = Flat.Storage.lsfId := Nat.mod_eq_of_lt (by decide)
  simp only [Nat.reducePow] at lsf
  obtain ⟨m4,g4,r4,k4,hd⟩ := bindRun (f := f+1952) (n := 1952+n)
    (auth := Edit.factHash 0 Flat.Storage.lsfId) (extra := 0)
    ⟨by mem_disch, by mem_simp; rw [fp3], by omega, by omega⟩ (by omega)
    (by unfold mword; mem_simp; exact c0) (by unfold mword; mem_simp; rw [lsf])
    (by unfold mword; mem_simp) e
  rw [hd] at p
  clear e
  ow at p
  obtain ⟨gas,eq⟩ := ric_ret p
  onorm at eq
  cases eq
  have wf4 := r4.wf
  refine ⟨_,gas,?_,?_,?_,?_,?_,St.congrStack ?_⟩
  · simp only [Nat.add_assoc, Nat.reduceAdd] at r4
    exact r4
  · intro i lo hi
    have e4 := k4 i lo (by omega)
    have e3 := k3 i lo (by omega)
    have e2 := k2 i lo (by omega)
    have e1 := k i lo hi
    unfold mword at e1 e2 e3 e4 ⊢
    rw [e4]
    mem_simp
    rw [e3]
    mem_simp
    rw [e2, e1]
  · have e4 := k4 (f+512) (by omega) (by omega)
    have e3 := k3 (f+512) (by omega) (by omega)
    unfold mword at e3 e4 ⊢
    rw [e4]
    mem_simp
    rw [e3]
    mem_simp
    exact b0
  · have e4 := k4 (f+544) (by omega) (by omega)
    have e3 := k3 (f+544) (by omega) (by omega)
    unfold mword at e3 e4 ⊢
    rw [e4]
    mem_simp
    rw [e3]
    mem_simp
    exact b1
  · have e4 := k4 (f+576) (by omega) (by omega)
    have e3 := k3 (f+576) (by omega) (by omega)
    unfold mword at e3 e4 ⊢
    rw [e4]
    mem_simp
    rw [e3]
    mem_simp
    exact b2
  · simp only [List.set, genesisStampOf, genesisContextOf, contextWord]

end Blanc.Lift.FlatSafeOwner
