import FlatV.EnrollmentDecode

/-! The one-time flag (`_oneTime`, entry 120) and the two policy branches of
the compiled enrollment helper `_valid` (entries 47 to 51). A successful
return also preserves the memory and stack underneath the argument. -/
namespace Blanc.Lift.FlatSafeOwner
open Jaune Blanc Blanc.Lift OwnerEvm
open Flat.Storage (Profile builtinCode builtinCode_lt builtinProfile)
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {s : Sevm} {b d : Devm} {M : Mem} {G off : Nat} {tag : B256} {S : List B256}

/-- Words of the proposed key in calldata. Offsets wrap as in the EVM. -/
def keyWord (s : Sevm) (off field : Nat) := cdw s ((off + field) % 2^256)

def OneTimeEnrollment (s : Sevm) (off : Nat) : Prop :=
  0 < keyWord s off 128 ∧ keyWord s off 128 ≤ 64 ∧
  keyWord s off 160 = 8 ∧ 0 < keyWord s off 64 ∧ keyWord s off 64 < 2^160

def ReusableEnrollment (s : Sevm) (off : Nat) : Prop :=
  keyWord s off 128 = 0 ∧ keyWord s off 96 = 0 ∧
    (keyWord s off 160 &&& 33 ≠ 0 → keyWord s off 64 = 0)

/-- `_oneTime(id)`: a built-in profile's constant flag, else the byte of the
stored profile's sixth word. -/
def oneTimeByte (s : Sevm) (b : Devm) (id : Nat) : Nat :=
  if builtinCode id ≠ 0 then (if (builtinProfile (builtinCode id)).oneTime then 1 else 0)
  else sto b s.currentTarget (mapSlot id 4 + 5) % 2^8

/-- The flag is the profile's `oneTime` as `_profile` reads it. -/
theorem oneTimeByte_profile (s : Sevm) (b : Devm) (id : Nat) :
    oneTimeByte s b id ≠ 0 ↔ (profileWord (sto b s.currentTarget) id).oneTime = true := by
  unfold oneTimeByte profileWord tableAt
  split
  · split <;> simp_all
  · simp

theorem oneTimeByte_lt (s : Sevm) (b : Devm) (id : Nat) : oneTimeByte s b id < 256 := by
  unfold oneTimeByte
  split
  · split <;> decide
  · exact Nat.mod_lt _ (by decide)

theorem oneTimeByte_state {a : Devm} (h : a.state = b.state) (id : Nat) :
    oneTimeByte s a id = oneTimeByte s b id := by
  unfold oneTimeByte
  rw [sto_state h]

theorem oneTimeRun {id f n : Nat} (fork : CoveredFork s.benvStat.fork) (hid : id < 2^256)
    (room : Room M f (576+n))
    (run : SFunc.Run prog s (St b (Nat.toB256 id :: tag :: S) M G) t_1a1e_c120 (.returned d)) :
    ∃ a m g fe, a.state = b.state ∧ d = St a (Nat.toB256 (oneTimeByte s b id) :: S) m g ∧
      Room m fe n ∧ f ≤ fe ∧ fe ≤ f + 576 ∧ Keeps M m f := by
  have hS := fork.shanghaiOnwards
  have wf := room.wf
  have code := builtinCode_lt id
  have p := run.cut
  ow at p
  obtain ⟨_,_,e,p⟩ := enter (k := 138) (by decide) rfl p
  obtain ⟨_,rfl⟩ := builtinRun e
  clear e
  rw [Nat.mod_eq_of_lt hid] at p
  ow at p
  onorm at p
  simp only [mask8] at p
  rcases ric_branch p with ⟨h1,_,p⟩ | ⟨h1,_,p⟩
  · ow at p
    onorm at p
    okec at p
    ow at p
    onorm at p
    simp only [scratch] at p
    obtain ⟨_,p⟩ := ric_jump (by decide) rfl p
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    try onorm at h1
    cases eq
    have z : builtinCode id = 0 := by omega
    have sc := scratch_hash wf (Nat.toB256 id) (Nat.toB256 4)
    refine ⟨_,_,gas,f,by simp only [loadState],St.congrStack ?_,
      sc.room ⟨room.wf,room.free,room.low,by have := room.high; omega⟩,le_refl f,by omega,sc.keeps⟩
    simp only [List.set, oneTimeByte, z, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [mask8, Nat.add_comm 5 (mapSlot id 4)]
    rfl
  · ow at p
    obtain ⟨_,_,e,p⟩ := enter (k := 186) (by decide) rfl p
    try onorm at h1
    have z : builtinCode id ≠ 0 := by omega
    obtain ⟨m1,g1,r1,k1,at1,rfl⟩ := builtinProfileRun (n := n) (by omega) room e
    clear e
    ow at p
    obtain ⟨gas,eq⟩ := ric_ret p
    cases eq
    have hi := room.high
    have ad : (Bytes.toB256 [160] + Nat.toB256 (f + 384)).toNat = f + 384 + 160 := by
      onorm
      omega
    have v := at1.oneTime
    unfold mword at v
    rw [ad]
    have sc := (Scratch.refl r1.wf).read (f + 384 + 160) 32
    refine ⟨_,_,gas,f+576,rfl,St.congrStack ?_,sc.room r1,by omega,by omega,
      k1.thenKeep sc.keeps (le_refl f)⟩
    simp only [List.set, v, oneTimeByte, z, ne_eq, not_false_eq_true, ↓reduceIte]

/-! The shared failure tails of `_valid`: a run that returns from one of
these joins carried a cleared error flag. -/

theorem need47 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2694_c47 (.done (.returned d))) : flag = 0 := by
  ow at p
  rcases ric_branch p with ⟨h,_,p⟩ | ⟨h,_,_⟩
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  · exact eqCheck_ne_zero h

theorem need46 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2677_c46 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  · exact need47 p

theorem need45 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_265c_c45 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  · exact need46 p

theorem need50 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2758_c50 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
  · exact eqCheck_ne_zero h

private theorem need49 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_2729_c49 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  · exact need50 p

private theorem need48 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_270b_c48 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  · exact need49 p

private theorem need51 {flag : B256}
    (p : SFunc.RunCut prog s [] (St b (flag :: S) M G) t_27c7_c51 (.done (.returned d))) : flag = 0 := by
  ow at p
  obrto p with h
  · exact h
  · exact need50 p

/-- The one-time branch (`_oneTime(k.profile)` set): height 1 to 64, rights
exactly TX, a nonzero scope. -/
theorem enrollmentOneTime
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 off :: tag :: S) M G)
      t_26db_c47 (.done (.returned d))) : OneTimeEnrollment s off ∧ ∃ gas, d = St b S M gas := by
  ow at p
  onorm at p
  obtain ⟨_,p,size⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
  ow at p
  obrto p with height
  · ow at p
    onorm at p
    obtain ⟨_,p,_⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
    ow at p
    obrto p with maxHeight
    · ow at p
      onorm at p
      obtain ⟨_,p,rightSize⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
      ow at p
      obrto p with rights
      · ow at p
        onorm at p
        obtain ⟨_,p,scopeSize⟩ := enrollmentRead (k := 144) rfl enrollmentArg160 p
        ow at p
        obrto p with scope
        · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
        ow at p
        obtain ⟨_,eq⟩ := ric_ret p
        cases eq
        refine ⟨?_,_,rfl⟩
        onorm at height maxHeight rights scope
        simp only [mask8, mask160] at height maxHeight rights scope
        unfold OneTimeEnrollment keyWord
        simp only [Nat.reducePow] at size rightSize scopeSize height maxHeight rights scope ⊢
        omega
      exact (rights (need50 p)).elim
    exact (maxHeight (need49 p)).elim
  exact (height (need48 p)).elim

/-- The reusable branch: no height, no start, and a privileged key
(MANAGE or RECOVER) without scope. -/
theorem enrollmentReusable
    (p : SFunc.RunCut prog s [] (St b (Nat.toB256 off :: tag :: S) M G)
      t_278f_c47 (.done (.returned d))) : ReusableEnrollment s off ∧ ∃ gas, d = St b S M gas := by
  ow at p
  onorm at p
  obtain ⟨_,p,size⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
  ow at p
  obrto p with height
  · ow at p
    onorm at p
    obtain ⟨_,p,startSize⟩ := enrollmentRead (k := 88) rfl enrollmentArg64 p
    ow at p
    obrto p with start
    · ow at p
      onorm at p
      obtain ⟨_,p,rightSize⟩ := enrollmentRead (k := 145) rfl enrollmentArg8 p
      ow at p
      onorm at height start
      obrto p with rights
      · ow at p
        onorm at p
        obtain ⟨_,p,scopeSize⟩ := enrollmentRead (k := 144) rfl enrollmentArg160 p
        ow at p
        obrto p with scope
        · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
        ow at p
        obtain ⟨_,eq⟩ := ric_ret p
        cases eq
        refine ⟨?_,_,rfl⟩
        onorm at rights scope
        simp only [mask8, mask160, mask64] at height start scope
        unfold ReusableEnrollment keyWord
        simp only [Nat.reducePow] at size startSize scopeSize height start scope ⊢
        exact ⟨by omega, by omega, fun _ => by omega⟩
      ow at p
      obrto p with ok
      · exact (SFunc.RunCutP.false_of_noOk p (by decide)).elim
      ow at p
      obtain ⟨_,eq⟩ := ric_ret p
      cases eq
      refine ⟨?_,_,rfl⟩
      onorm at rights
      have small : cdw s ((off + 160) % 2^256) &&& 33 ≤ 33 := Nat.and_le_right
      simp only [mask8, mask64] at height start rights
      unfold ReusableEnrollment keyWord
      simp only [Nat.reducePow] at size startSize height start rights small ⊢
      exact ⟨by omega, by omega, fun h => by omega⟩
    exact (start (need50 p)).elim
  exact (height (need51 p)).elim

end Blanc.Lift.FlatSafeOwner
